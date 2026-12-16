import Target
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

open Finset

/-- Every segment in the set can be extended a little at its first point. -/
def m316_RelOpen {d : ℕ} (C : Set (Pt316 d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ e : ℝ, 0 < e ∧ x + e • (x - y) ∈ C

theorem m316_shrink {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) {z v : Pt316 d} {e t : ℝ}
    (hz : z ∈ C) (hv : z + e • v ∈ C) (ht : 0 ≤ t) (hte : t ≤ e) : z + t • v ∈ C := by
  rcases eq_or_lt_of_le (ht.trans hte) with h | h
  · have : t = 0 := by linarith
    simpa [this] using hz
  · have h1 : 0 ≤ t / e := by positivity
    have h2 : t / e ≤ 1 := (div_le_one h).2 hte
    have h3 := hC hz hv (sub_nonneg.2 h2) h1 (by ring)
    convert h3 using 1
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ h.ne']

/-- A relatively open convex set absorbs its directions at each of its points. -/
theorem m316_absorb {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) (ho : m316_RelOpen C) {z : Pt316 d}
    (hz : z ∈ C) {v : Pt316 d} (hv : v ∈ vectorSpan ℝ C) :
    ∃ e : ℝ, 0 < e ∧ z + e • v ∈ C ∧ z + e • (-v) ∈ C := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hz] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨e, he, h⟩ := ho z hz y hy
    refine ⟨min e 1, lt_min he one_pos, ?_, ?_⟩
    · refine m316_shrink hC (e := 1) hz ?_ (le_min he.le zero_le_one) (min_le_right _ _)
      simpa using hy
    · refine m316_shrink hC (e := e) hz ?_ (le_min he.le zero_le_one) (min_le_left _ _)
      simpa using h
  | zero => exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
  | add u v _ _ hu hv =>
    obtain ⟨e, he, h1, h2⟩ := hu
    obtain ⟨e', he', h3, h4⟩ := hv
    have hm : 0 < min e e' := lt_min he he'
    have key : ∀ a b : Pt316 d, z + e • a ∈ C → z + e' • b ∈ C →
        z + (min e e' / 2) • (a + b) ∈ C := by
      intro a b ha hb
      have h5 := hC (m316_shrink hC hz ha hm.le (min_le_left _ _))
        (m316_shrink hC hz hb hm.le (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert h5 using 1
      module
    refine ⟨min e e' / 2, by positivity, key u v h1 h3, ?_⟩
    rw [neg_add]
    exact key _ _ h2 h4
  | smul a v _ hv =>
    obtain ⟨e, he, h1, h2⟩ := hv
    rcases lt_trichotomy a 0 with h | h | h
    · refine ⟨e / (-a), div_pos he (neg_pos.2 h), ?_, ?_⟩
      · convert h2 using 2
        rw [smul_smul, smul_neg, ← neg_smul]
        congr 1
        have : a ≠ 0 := h.ne
        rw [div_neg, neg_mul, div_mul_cancel₀ _ this]
      · convert h1 using 2
        rw [← neg_smul, smul_smul]
        congr 1
        exact div_mul_cancel₀ _ (neg_ne_zero.2 h.ne)
    · subst h
      exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
    · refine ⟨e / a, div_pos he h, ?_, ?_⟩
      · convert h1 using 2
        rw [smul_smul, div_mul_cancel₀ _ h.ne']
      · convert h2 using 2
        rw [← smul_neg, smul_smul, div_mul_cancel₀ _ h.ne']

/-- The points with a given coordinate. -/
def m316_slice {d : ℕ} (C : Set (Pt316 d)) (m : Fin d) (c : ℝ) : Set (Pt316 d) := {x | x ∈ C ∧ x m = c}

/-- Bounded convex sets that are compact or relatively open. -/
structure m316_Good {d : ℕ} (b : Bool) (C : Set (Pt316 d)) : Prop where
  convex : Convex ℝ C
  bounded : ∃ R : ℝ, ∀ x ∈ C, ∀ i, |x i| ≤ R
  compact : b = true → IsCompact C
  relopen : b = false → m316_RelOpen C

theorem m316_slice_good {d : ℕ} {b : Bool} {C : Set (Pt316 d)} (h : m316_Good b C) (m : Fin d) (c : ℝ) :
    m316_Good b (m316_slice C m c) where
  convex := by
    intro x hx y hy s t hs ht hst
    refine ⟨h.convex hx.1 hy.1 hs ht hst, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, ← add_mul, hst, one_mul]
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun x hx => hR x hx.1⟩
  compact := fun hb =>
    (h.compact hb).inter_right (isClosed_eq (continuous_apply m) continuous_const)
  relopen := by
    intro hb x hx y hy
    obtain ⟨e, he, h1⟩ := h.relopen hb x hx.1 y hy.1
    refine ⟨e, he, h1, ?_⟩
    simp [hx.2, hy.2]

open Classical in
/-- The Euler characteristic of a set of one of the two kinds. -/
noncomputable def m316_chi {d : ℕ} (b : Bool) (C : Set (Pt316 d)) : ℤ :=
  if C = ∅ then 0 else if b = true then 1 else (-1) ^ Module.finrank ℝ (vectorSpan ℝ C)

theorem m316_chi_empty {d : ℕ} (b : Bool) : m316_chi b (∅ : Set (Pt316 d)) = 0 := by simp [m316_chi]

theorem m316_chi_true {d : ℕ} {C : Set (Pt316 d)} (h : C.Nonempty) : m316_chi true C = 1 := by
  simp [m316_chi, h.ne_empty]

theorem m316_chi_false {d : ℕ} {C : Set (Pt316 d)} (h : C.Nonempty) :
    m316_chi false C = (-1) ^ Module.finrank ℝ (vectorSpan ℝ C) := by
  simp [m316_chi, h.ne_empty]

/-- A slice in a direction that varies loses one dimension. -/
theorem m316_slice_dim {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) (ho : m316_RelOpen C) {m : Fin d}
    {x y : Pt316 d} (hx : x ∈ C) (hy : y ∈ C) (hxy : x m ≠ y m) {c : ℝ}
    (hs : (m316_slice C m c).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ C) = Module.finrank ℝ (vectorSpan ℝ (m316_slice C m c)) + 1 := by
  obtain ⟨z, hz⟩ := hs
  set W := vectorSpan ℝ C with hW
  let φ : W →ₗ[ℝ] ℝ := (LinearMap.proj m : Pt316 d →ₗ[ℝ] ℝ).domRestrict W
  have hφ : LinearMap.range φ = ⊤ := by
    have h1 : y - x ∈ W := vsub_mem_vectorSpan ℝ hy hx
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / (y m - x m)) • ⟨y - x, h1⟩, ?_⟩
    have h2 : y m - x m ≠ 0 := sub_ne_zero.2 hxy.symm
    simp [φ, LinearMap.domRestrict_apply, div_mul_cancel₀ _ h2]
  have hker : vectorSpan ℝ (m316_slice C m c) = (LinearMap.ker φ).map W.subtype := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      refine Submodule.mem_map.2 ⟨⟨p - q, vsub_mem_vectorSpan ℝ hp.1 hq.1⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      simp [φ, LinearMap.domRestrict_apply, hp.2, hq.2]
    · rintro v hv
      obtain ⟨⟨v, hvW⟩, hv0, rfl⟩ := Submodule.mem_map.1 hv
      rw [LinearMap.mem_ker] at hv0
      have hv0 : v m = 0 := by simpa [φ, LinearMap.domRestrict_apply] using hv0
      obtain ⟨e, he, h1, -⟩ := m316_absorb hC ho hz.1 hvW
      have h2 : z + e • v ∈ m316_slice C m c := ⟨h1, by simp [hv0, hz.2]⟩
      have h3 := vsub_mem_vectorSpan ℝ h2 hz
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      have h4 := Submodule.smul_mem _ e⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at h4
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ, finrank_top, Module.finrank_self] at h1
  rw [hker, Submodule.finrank_map_subtype_eq]
  omega

theorem m316_between {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) {p q : Pt316 d} (hp : p ∈ C)
    (hq : q ∈ C) {m : Fin d} {c : ℝ} (h1 : p m ≤ c) (h2 : c ≤ q m) : (m316_slice C m c).Nonempty := by
  rcases eq_or_lt_of_le h1 with h | h
  · exact ⟨p, hp, h⟩
  · have h3 : 0 < q m - p m := by linarith
    refine ⟨((q m - c) / (q m - p m)) • p + ((c - p m) / (q m - p m)) • q,
      hC hp hq (div_nonneg (by linarith) h3.le) (div_nonneg (by linarith) h3.le) ?_, ?_⟩
    · field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- The characteristic of a set is the sum of the jumps of the characteristics of its slices. -/
theorem m316_jumps {d : ℕ} {b : Bool} {C : Set (Pt316 d)} (h : m316_Good b C) (m : Fin d) :
    ∃ X₀ : Finset ℝ, ∀ X : Finset ℝ, X₀ ⊆ X → ∀ e : ℝ, 0 < e →
      (∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y) →
      ∑ c ∈ X, (m316_chi b (m316_slice C m c) - m316_chi b (m316_slice C m (c + e))) = m316_chi b C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun X _ e _ _ => ?_⟩
    have : ∀ c, m316_slice (∅ : Set (Pt316 d)) m c = ∅ := fun c => by ext x; simp [m316_slice]
    simp [this, m316_chi_empty]
  -- it suffices to find one jump
  have jump : ∀ (a : ℝ) (X : Finset ℝ) (e : ℝ), a ∈ X →
      (∀ c ∈ X, m316_chi b (m316_slice C m c) - m316_chi b (m316_slice C m (c + e)) = if c = a then m316_chi b C else 0) →
      ∑ c ∈ X, (m316_chi b (m316_slice C m c) - m316_chi b (m316_slice C m (c + e))) = m316_chi b C := by
    intro a X e ha hX
    rw [Finset.sum_congr rfl hX, Finset.sum_ite_eq' X a, ite_eq_left ha]
  have hempty : ∀ c, ¬ (m316_slice C m c).Nonempty → m316_chi b (m316_slice C m c) = 0 := by
    intro c hc
    rw [Set.not_nonempty_iff_eq_empty.1 hc, m316_chi_empty]
  cases b with
  | true =>
    have hcomp := h.compact rfl
    obtain ⟨p, hp, hpm⟩ := hcomp.exists_isMinOn hne (continuous_apply m).continuousOn
    obtain ⟨q, hq, hqm⟩ := hcomp.exists_isMaxOn hne (continuous_apply m).continuousOn
    have hiff : ∀ c, (m316_slice C m c).Nonempty ↔ p m ≤ c ∧ c ≤ q m := by
      intro c
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hpm hz, hqm hz⟩
      · rintro ⟨h1, h2⟩
        exact m316_between h.convex hp hq h1 h2
    have hv : ∀ c, m316_chi true (m316_slice C m c) = if p m ≤ c ∧ c ≤ q m then 1 else 0 := by
      intro c
      split_ifs with hc
      · exact m316_chi_true ((hiff c).2 hc)
      · exact hempty c fun h' => hc ((hiff c).1 h')
    refine ⟨{p m, q m}, fun X hX e he hgap => jump (q m) X e (hX (by simp)) fun c hc => ?_⟩
    have hpX : p m ∈ X := hX (by simp)
    have hqX : q m ∈ X := hX (by simp)
    have hpq : p m ≤ q m := hpm hq
    rw [hv, hv, m316_chi_true hne]
    rcases lt_trichotomy c (q m) with h1 | h1 | h1
    · have h2 := hgap c hc _ hqX h1
      rw [ite_eq_right (c := c = q m) h1.ne]
      rcases lt_or_ge c (p m) with h3 | h3
      · have h4 := hgap c hc _ hpX h3
        rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · rw [ite_eq_left ⟨h3, h1.le⟩, ite_eq_left ⟨by linarith, h2.le⟩]
        rfl
    · subst h1
      rw [ite_eq_left ⟨hpq, le_rfl⟩, ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (c := c = q m) h1.ne', ite_eq_right (by rintro ⟨-, h⟩; linarith),
        ite_eq_right (by rintro ⟨-, h⟩; linarith)]
      rfl
  | false =>
    have ho := h.relopen rfl
    by_cases hconst : ∀ x ∈ C, ∀ y ∈ C, x m = y m
    · obtain ⟨p, hp⟩ := hne
      have hs : m316_slice C m (p m) = C := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hconst x hx p hp⟩⟩
      have hs' : ∀ c, c ≠ p m → m316_chi false (m316_slice C m c) = 0 := by
        intro c hc
        refine hempty c ?_
        rintro ⟨x, hx, rfl⟩
        exact hc (hconst x hx p hp)
      refine ⟨{p m}, fun X hX e he hgap => jump (p m) X e (hX (by simp)) fun c hc => ?_⟩
      have hpX : p m ∈ X := hX (by simp)
      have h1 : c + e ≠ p m := by
        rcases lt_trichotomy c (p m) with h1 | h1 | h1
        · exact (hgap c hc _ hpX h1).ne
        · intro h; linarith
        · intro h; linarith
      rw [hs' _ h1, sub_zero]
      split_ifs with h2
      · rw [h2, hs]
      · exact hs' c h2
    · push Not at hconst
      obtain ⟨x, hx, y, hy, hxy⟩ := hconst
      obtain ⟨R, hR⟩ := h.bounded
      set I : Set ℝ := (fun z : Pt316 d => z m) '' C with hI
      have hIne : I.Nonempty := hne.image _
      have hIb : BddBelow I := ⟨-R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).1⟩
      have hIa : BddAbove I := ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).2⟩
      have hiff : ∀ c, (m316_slice C m c).Nonempty ↔ sInf I < c ∧ c < sSup I := by
        intro c
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwz⟩ : ∃ w ∈ C, w m ≠ z m := by
            by_cases h1 : x m = z m
            · exact ⟨y, hy, fun h2 => hxy (h1.trans h2.symm)⟩
            · exact ⟨x, hx, h1⟩
          obtain ⟨e, he, h1, h2⟩ := m316_absorb h.convex ho hz (vsub_mem_vectorSpan ℝ hw hz)
          have h3 := csInf_le hIb ⟨_, h1, rfl⟩
          have h4 := csInf_le hIb ⟨_, h2, rfl⟩
          have h5 := le_csSup hIa ⟨_, h1, rfl⟩
          have h6 := le_csSup hIa ⟨_, h2, rfl⟩
          simp only [vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply,
            smul_eq_mul] at h3 h4 h5 h6
          rcases lt_or_gt_of_ne hwz with h7 | h7
          · have h8 : 0 < e * (z m - w m) := mul_pos he (by linarith)
            constructor <;> nlinarith
          · have h8 : 0 < e * (w m - z m) := mul_pos he (by linarith)
            constructor <;> nlinarith
        · rintro ⟨h1, h2⟩
          obtain ⟨_, ⟨p, hp, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hIne h1
          obtain ⟨_, ⟨q, hq, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hIne h2
          exact m316_between h.convex hp hq h3.le h4.le
      have hv : ∀ c, m316_chi false (m316_slice C m c) =
          if sInf I < c ∧ c < sSup I then -m316_chi false C else 0 := by
        intro c
        split_ifs with hc
        · have h1 := (hiff c).2 hc
          rw [m316_chi_false h1, m316_chi_false hne, m316_slice_dim h.convex ho hx hy hxy h1, pow_succ]
          ring
        · exact hempty c fun h' => hc ((hiff c).1 h')
      have hlt : sInf I < sSup I := by
        have := (hiff (x m)).1 ⟨x, hx, rfl⟩
        exact this.1.trans this.2
      refine ⟨{sInf I, sSup I}, fun X hX e he hgap => jump (sInf I) X e (hX (by simp))
        fun c hc => ?_⟩
      have hpX : sInf I ∈ X := hX (by simp)
      have hqX : sSup I ∈ X := hX (by simp)
      rw [hv, hv]
      rcases lt_trichotomy c (sInf I) with h1 | h1 | h1
      · have h2 := hgap c hc _ hpX h1
        rw [ite_eq_right (c := c = sInf I) h1.ne, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · have h2 := hgap c hc _ hqX (h1 ▸ hlt)
        rw [ite_eq_left (c := c = sInf I) h1, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_left ⟨by linarith, h2⟩]
        ring
      · rw [ite_eq_right (c := c = sInf I) h1.ne']
        rcases lt_or_ge c (sSup I) with h3 | h3
        · have h2 := hgap c hc _ hqX h3
          rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left ⟨by linarith, h2⟩, sub_self]
        · rw [ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith)]
          rfl

theorem m316_exists_gap (X : Finset ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y := by
  classical
  have key : ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 < p.2) →
      ∃ e : ℝ, 0 < e ∧ ∀ p ∈ P, p.1 + e < p.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | insert q P _ ih =>
      intro hP
      obtain ⟨e, he, h⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hq := hP q (Finset.mem_insert_self _ _)
      refine ⟨min e ((q.2 - q.1) / 2), lt_min he (by linarith), fun p hp => ?_⟩
      have h1 := min_le_left e ((q.2 - q.1) / 2)
      have h2 := min_le_right e ((q.2 - q.1) / 2)
      rcases Finset.mem_insert.1 hp with rfl | hp
      · linarith
      · linarith [h p hp]
  obtain ⟨e, he, h⟩ := key ((X ×ˢ X).filter fun p => p.1 < p.2) (by simp)
  exact ⟨e, he, fun x hx y hy hxy => h (x, y) (by simp [hx, hy, hxy])⟩

open Classical in
/-- A linear relation between indicators gives the same relation between characteristics. -/
theorem m316_chi_relation {d : ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → Bool) (m : ℕ) :
    ∀ C : ι → Set (Pt316 d), (∀ i, m316_Good (b i) (C i)) →
      (∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, ∀ k : Fin d, m ≤ k.val → x k = y k) →
      (∀ x, ∑ i, (if x ∈ C i then e i else 0) = 0) → ∑ i, e i * m316_chi (b i) (C i) = 0 := by
  induction m with
  | zero =>
    intro C _ hagree hsum
    by_cases hne : ∃ i, (C i).Nonempty
    · obtain ⟨i₀, p, hp⟩ := hne
      rw [← hsum p]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (C i).eq_empty_or_nonempty with h | h
      · rw [h, m316_chi_empty]
        simp
      · have h1 : C i = {p} := by
          obtain ⟨q, hq⟩ := h
          ext x
          constructor
          · intro hx
            exact funext fun k => hagree i i₀ x hx p hp k (Nat.zero_le _)
          · rintro rfl
            have : x = q := funext fun k => hagree i₀ i x hp q hq k (Nat.zero_le _)
            exact this ▸ hq
        rw [h1]
        have h2 : m316_chi (b i) ({p} : Set (Pt316 d)) = 1 := by
          cases b i with
          | true => exact m316_chi_true (Set.singleton_nonempty p)
          | false => rw [m316_chi_false (Set.singleton_nonempty p), vectorSpan_singleton, finrank_bot,
              pow_zero]
        simp [h2]
    · push Not at hne
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hne i, m316_chi_empty, mul_zero]
  | succ m ih =>
    intro C hgood hagree hsum
    by_cases hm : m < d
    · have hzero : ∀ c, ∑ i, e i * m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ c) = 0 := by
        intro c
        refine ih (fun i => m316_slice (C i) ⟨m, hm⟩ c) (fun i => m316_slice_good (hgood i) _ c) ?_ ?_
        · intro i j x hx y hy k hk
          rcases eq_or_lt_of_le hk with h | h
          · have : k = ⟨m, hm⟩ := Fin.ext h.symm
            rw [this, hx.2, hy.2]
          · exact hagree i j x hx.1 y hy.1 k h
        · intro x
          by_cases hx : x ⟨m, hm⟩ = c
          · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hsum x)
            simp [m316_slice, hx]
          · simp [m316_slice, hx]
      choose X₀ hX₀ using fun i => m316_jumps (hgood i) ⟨m, hm⟩
      obtain ⟨δ, hδ, hgap⟩ := m316_exists_gap (Finset.univ.biUnion X₀)
      have h1 : ∀ i, m316_chi (b i) (C i) = ∑ c ∈ Finset.univ.biUnion X₀,
          (m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ c) - m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ (c + δ))) :=
        fun i => (hX₀ i _ (Finset.subset_biUnion_of_mem X₀ (Finset.mem_univ i)) δ hδ hgap).symm
      calc ∑ i, e i * m316_chi (b i) (C i)
          = ∑ c ∈ Finset.univ.biUnion X₀,
            (∑ i, e i * m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ c) -
              ∑ i, e i * m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ (c + δ))) := by
            simp only [← Finset.sum_sub_distrib, ← mul_sub]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [h1 i, Finset.mul_sum]
        _ = 0 := by simp [hzero]
    · exact ih C hgood (fun i j x hx y hy k hk => absurd k.isLt (by omega)) hsum

/-- Nonnegative weights on `T` with sum one that represent `x`. -/
def m316_Rep {d : ℕ} (T : Finset (Pt316 d)) (x : Pt316 d) (w : Pt316 d → ℝ) : Prop :=
  (∀ t ∈ T, 0 ≤ w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x

/-- The relative interior of the convex hull: all weights are positive. -/
def m316_ri {d : ℕ} (T : Finset (Pt316 d)) : Set (Pt316 d) :=
  {x | ∃ w : Pt316 d → ℝ, (∀ t ∈ T, 0 < w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x}

theorem m316_mem_hull_iff {d : ℕ} {T : Finset (Pt316 d)} {x : Pt316 d} :
    x ∈ convexHull ℝ (T : Set (Pt316 d)) ↔ ∃ w, m316_Rep T x w := by
  rw [Finset.mem_convexHull']
  rfl

theorem m316_rep_mix {d : ℕ} {T : Finset (Pt316 d)} {x y : Pt316 d} {v w : Pt316 d → ℝ}
    (hv : m316_Rep T x v) (hw : m316_Rep T y w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    m316_Rep T (a • x + b • y) (fun t => a * v t + b * w t) := by
  refine ⟨fun t ht => add_nonneg (mul_nonneg ha (hv.1 t ht)) (mul_nonneg hb (hw.1 t ht)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv.2.1, hw.2.1, mul_one, mul_one,
      hab]
  · rw [← hv.2.2, ← hw.2.2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [add_smul, smul_smul, smul_smul]

theorem m316_ri_mix {d : ℕ} {T : Finset (Pt316 d)} {x y : Pt316 d} (hx : x ∈ m316_ri T)
    (hy : y ∈ convexHull ℝ (T : Set (Pt316 d))) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • x + b • y ∈ m316_ri T := by
  obtain ⟨v, hv, hv1, hvx⟩ := hx
  obtain ⟨w, hw⟩ := m316_mem_hull_iff.1 hy
  have h := m316_rep_mix (v := v) ⟨fun t ht => (hv t ht).le, hv1, hvx⟩ hw ha.le hb hab
  exact ⟨_, fun t ht => add_pos_of_pos_of_nonneg (mul_pos ha (hv t ht))
    (mul_nonneg hb (hw.1 t ht)), h.2⟩

theorem m316_ri_subset {d : ℕ} (T : Finset (Pt316 d)) : m316_ri T ⊆ convexHull ℝ (T : Set (Pt316 d)) := by
  rintro x ⟨w, hw, h⟩
  exact m316_mem_hull_iff.2 ⟨w, fun t ht => (hw t ht).le, h⟩

theorem m316_ri_nonempty {d : ℕ} {T : Finset (Pt316 d)} (h : T.Nonempty) : (m316_ri T).Nonempty := by
  have h1 : (0 : ℝ) < T.card := by exact_mod_cast h.card_pos
  refine ⟨_, fun _ => (T.card : ℝ)⁻¹, fun _ _ => inv_pos.2 h1, ?_, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1.ne']

theorem m316_ri_relopen {d : ℕ} (T : Finset (Pt316 d)) : m316_RelOpen (m316_ri T) := by
  rintro x ⟨v, hv, hv1, rfl⟩ y ⟨w, hw, hw1, rfl⟩
  have hne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h] at hv1
    · exact h
  obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image v hne
  have h0 := hv t₀ ht₀
  refine ⟨v t₀, h0, fun t => v t + v t₀ * (v t - w t), fun t ht => ?_, ?_, ?_⟩
  · have h1 : w t ≤ 1 := hw1 ▸ Finset.single_le_sum (fun s hs => (hw s hs).le) ht
    have h2 := hmin t ht
    have h3 := mul_pos h0 (hv t ht)
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hv1, hw1]
    ring
  · rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    module

theorem m316_hull_bounded {d : ℕ} (T : Finset (Pt316 d)) :
    ∃ R : ℝ, ∀ x ∈ convexHull ℝ (T : Set (Pt316 d)), ∀ i, |x i| ≤ R := by
  have h := isBounded_convexHull.2 (T.finite_toSet.isBounded)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
  exact ⟨R, fun x hx i => (norm_le_pi_norm x i).trans (hR x hx)⟩

theorem m316_ri_good {d : ℕ} (T : Finset (Pt316 d)) : m316_Good false (m316_ri T) where
  convex := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      simpa [← h, this] using hy
    · exact m316_ri_mix hx (m316_ri_subset T hy) h hb hab
  bounded := by
    obtain ⟨R, hR⟩ := m316_hull_bounded T
    exact ⟨R, fun x hx => hR x (m316_ri_subset T hx)⟩
  compact := by simp
  relopen := fun _ => m316_ri_relopen T

theorem m316_hull_good {d : ℕ} (T : Finset (Pt316 d)) :
    m316_Good true (convexHull ℝ (T : Set (Pt316 d))) where
  convex := convex_convexHull ℝ _
  bounded := m316_hull_bounded T
  compact := fun _ => T.finite_toSet.isCompact_convexHull ℝ
  relopen := by simp

theorem m316_span_ri {d : ℕ} (T : Finset (Pt316 d)) :
    vectorSpan ℝ (m316_ri T) = vectorSpan ℝ (T : Set (Pt316 d)) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ (m316_ri_subset T hp))
      (convexHull_subset_affineSpan _ (m316_ri_subset T hq))
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨s, hs, t, ht, rfl⟩
    obtain ⟨c, hc⟩ := m316_ri_nonempty ⟨s, hs⟩
    have key : ∀ u ∈ T, (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • u ∈ m316_ri T := fun u hu =>
      m316_ri_mix hc (subset_convexHull ℝ _ hu) (by norm_num) (by norm_num) (by norm_num)
    have h := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ (key s hs) (key t ht))
    have e : s - t = (2 : ℝ) • (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • s) -
        ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • t)) := by module
    change s - t ∈ vectorSpan ℝ (m316_ri T)
    rw [e]
    exact h

/-- Every point of the hull is in the relative interior of a face. -/
theorem m316_exists_face {d : ℕ} {S : Finset (Pt316 d)} {x : Pt316 d}
    (hx : x ∈ convexHull ℝ (S : Set (Pt316 d))) : ∃ T, T ⊆ S ∧ supporting316 S T ∧ x ∈ m316_ri T := by
  classical
  obtain ⟨w₀, hw₀⟩ := m316_mem_hull_iff.1 hx
  set T := S.filter fun t => ∃ w, m316_Rep S x w ∧ 0 < w t with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hzero : ∀ w, m316_Rep S x w → ∀ t ∈ S, t ∉ T → w t = 0 := by
    intro w hw t ht htT
    by_contra h
    exact htT (Finset.mem_filter.2 ⟨ht, w, hw, lt_of_le_of_ne (hw.1 t ht) (Ne.symm h)⟩)
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : ∑ t ∈ S, w₀ t = 0 := Finset.sum_eq_zero fun t ht => hzero w₀ hw₀ t ht (by simp [h])
    rw [hw₀.2.1] at h1
    exact one_ne_zero h1
  -- one representation that uses all of `T`
  have hall : ∀ U : Finset (Pt316 d), U ⊆ T → ∃ w, m316_Rep S x w ∧ ∀ t ∈ U, 0 < w t := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨w₀, hw₀, by simp⟩
    | insert s U _ ih =>
      intro hU
      obtain ⟨v, hv, hvU⟩ := ih fun t ht => hU (Finset.mem_insert_of_mem ht)
      obtain ⟨-, w, hw, hws⟩ := Finset.mem_filter.1 (hU (Finset.mem_insert_self s U))
      have h3 := m316_rep_mix hv hw (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x by module] at h3
      refine ⟨_, h3, ?_⟩
      intro t ht
      have h1 := hv.1 t (hTS (hU ht))
      have h2 := hw.1 t (hTS (hU ht))
      rcases Finset.mem_insert.1 ht with rfl | ht
      · have := hws; positivity
      · have := hvU t ht; positivity
  obtain ⟨w, hw, hwT⟩ := hall T subset_rfl
  have hxT : x ∈ m316_ri T := by
    refine ⟨w, hwT, ?_, ?_⟩
    · rw [← hw.2.1]
      exact Finset.sum_subset hTS fun t ht htT => hzero w hw t ht htT
    · rw [← hw.2.2]
      refine Finset.sum_subset hTS fun t ht htT => ?_
      rw [hzero w hw t ht htT, zero_smul]
  refine ⟨T, hTS, ⟨hne, ?_⟩, hxT⟩
  set V := vectorSpan ℝ (m316_ri T) with hV
  have hTV : ∀ t ∈ T, t - x ∈ V := by
    intro t ht
    have h1 := m316_ri_mix hxT (subset_convexHull ℝ _ ht) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ h1 hxT)
    convert h2 using 1
    simp only [vsub_eq_sub]
    module
  let A : Set (Pt316 d) := convexHull ℝ ((S \ T : Finset (Pt316 d)) : Set (Pt316 d))
  let B : Set (Pt316 d) := {z | z - x ∈ V}
  have hA : IsCompact A := (S \ T).finite_toSet.isCompact_convexHull ℝ
  have hBc : Convex ℝ B := by
    intro y hy z hz a b _ _ hab
    have h1 := V.add_mem (V.smul_mem a hy) (V.smul_mem b hz)
    change a • y + b • z - x ∈ V
    convert h1 using 1
    rw [show a = 1 - b by linarith]
    module
  have hBcl : IsClosed B :=
    (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.sub continuous_const)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    obtain ⟨c, hc0, hc1, hcy⟩ := m316_mem_hull_iff.1 hyA
    obtain ⟨e, he, -, h2⟩ := m316_absorb (m316_ri_good T).convex (m316_ri_relopen T) hxT hyB
    obtain ⟨v, hv0, hv1, hvx⟩ := h2
    -- extend both by zero to `S`
    have hc' : m316_Rep S y (fun t => if t ∈ T then 0 else c t) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact le_rfl
        · exact hc0 t (Finset.mem_sdiff.2 ⟨ht, h⟩)
      · rw [← hc1, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_right (Finset.mem_sdiff.1 ht).2
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
      · rw [← hcy, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_right (Finset.mem_sdiff.1 ht).2]
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
    have hv' : m316_Rep S (x + e • (-(y - x))) (fun t => if t ∈ T then v t else 0) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact (hv0 t h).le
        · exact le_rfl
      · rw [← hv1, ← Finset.sum_subset hTS]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_left ht
        · intro t _ h
          simp [h]
      · rw [← hvx, ← Finset.sum_subset hTS]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_left ht]
        · intro t _ h
          simp [h]
    have h1e : 0 < 1 + e := by linarith
    have hmix := m316_rep_mix hv' hc' (a := 1 / (1 + e)) (b := e / (1 + e)) (by positivity)
      (by positivity) (by field_simp)
    have hxx : (1 / (1 + e)) • (x + e • (-(y - x))) + (e / (1 + e)) • y = x := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [hxx] at hmix
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ S \ T, 0 < c t := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hc1] at this
      linarith
    have h3 := hzero _ hmix t (Finset.mem_sdiff.1 ht).1 (Finset.mem_sdiff.1 ht).2
    simp only [(Finset.mem_sdiff.1 ht).2, ite_false, mul_zero, zero_add] at h3
    have h4 : 0 < e / (1 + e) * c t := by positivity
    exact h4.ne' h3
  obtain ⟨L, u, v, hLA, huv, hLB⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) hA hBc hBcl hdisj
  have hLV : ∀ z ∈ V, L z = 0 := by
    intro z hz
    by_contra h
    have h1 := hLB (x + ((v - L x) / L z) • z) (by
      change x + ((v - L x) / L z) • z - x ∈ V
      rw [add_sub_cancel_left]
      exact V.smul_mem _ hz)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h1
    linarith
  have hLT : ∀ t ∈ T, L t = L x := by
    intro t ht
    have := hLV _ (hTV t ht)
    rw [map_sub] at this
    linarith
  have hLS : ∀ t ∈ S, t ∉ T → L t < L x := by
    intro t ht htT
    have h1 := hLA t (subset_convexHull ℝ _ (by simp [ht, htT]))
    have h2 := hLB x (by change x - x ∈ V; rw [sub_self]; exact V.zero_mem)
    linarith
  refine ⟨L.toLinearMap, L x, fun t ht => ?_, fun t ht => ⟨fun h => hLT t h, fun h => ?_⟩⟩
  · by_cases h : t ∈ T
    · exact (hLT t h).le
    · exact (hLS t ht h).le
  · by_contra h'
    exact (hLS t ht h').ne h

theorem m316_face_subset_of_mem {d : ℕ} {S T U : Finset (Pt316 d)} (hT : supporting316 S T) (hTS : T ⊆ S)
    (hUS : U ⊆ S) {x : Pt316 d} (hxT : x ∈ m316_ri T) (hxU : x ∈ m316_ri U) : U ⊆ T := by
  obtain ⟨-, L, a, hL, hLT⟩ := hT
  obtain ⟨v, -, hv1, hvx⟩ := hxT
  obtain ⟨w, hw, hw1, hwx⟩ := hxU
  have h1 : L x = a := by
    rw [← hvx, map_sum]
    calc ∑ t ∈ T, L (v t • t) = ∑ t ∈ T, v t * a := Finset.sum_congr rfl fun t ht => by
          rw [map_smul, smul_eq_mul, (hLT t (hTS ht)).1 ht]
      _ = a := by rw [← Finset.sum_mul, hv1, one_mul]
  have h2 : ∑ t ∈ U, w t * (a - L t) = 0 := by
    have h3 : ∑ t ∈ U, w t * L t = a := by
      rw [← h1, ← hwx, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, h3, one_mul, sub_self]
  intro t ht
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hw t ht).le (sub_nonneg.2 (hL t (hUS ht)))).1 h2 t ht
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (hw t ht).ne'
  · exact (hLT t (hUS ht)).2 (by linarith)

open Classical in
/-- Euler's relation for all nonempty faces, the whole set included. -/
theorem m316_euler {d : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) :
    ∑ T ∈ S.powerset.filter (fun T => supporting316 S T), (-1 : ℤ) ^ dim316 T = 1 := by
  set Φ := S.powerset.filter (fun T => supporting316 S T) with hΦ
  have hmem : ∀ T, T ∈ Φ ↔ T ⊆ S ∧ supporting316 S T := by
    intro T
    simp only [hΦ, Finset.mem_filter, Finset.mem_powerset]
  have h := m316_chi_relation (d := d) (ι := Option Φ) (fun i => i.elim 1 fun _ => -1)
    (fun i => i.elim true fun _ => false) d
    (fun i => i.elim (convexHull ℝ (S : Set (Pt316 d))) fun T => m316_ri T.1)
    (by
      rintro (_ | T)
      · exact m316_hull_good S
      · exact m316_ri_good T.1)
    (fun i j x _ y _ k hk => absurd k.isLt (by omega))
    (by
      intro x
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      by_cases hx : x ∈ convexHull ℝ (S : Set (Pt316 d))
      · obtain ⟨T, hTS, hT, hxT⟩ := m316_exists_face hx
        rw [Finset.sum_eq_single (⟨T, (hmem T).2 ⟨hTS, hT⟩⟩ : Φ)]
        · simp [hx, hxT]
        · rintro ⟨U, hU⟩ - hne
          obtain ⟨hUS, hU⟩ := (hmem U).1 hU
          refine ite_eq_right fun hxU => hne (Subtype.ext ?_)
          exact (m316_face_subset_of_mem hT hTS hUS hxT hxU).antisymm
            (m316_face_subset_of_mem hU hUS hTS hxU hxT)
        · simp
      · refine (congrArg₂ (· + ·) (ite_eq_right hx) (Finset.sum_eq_zero fun T _ =>
          ite_eq_right fun hxT => hx ?_)).trans (add_zero (0 : ℤ))
        exact convexHull_mono (by exact_mod_cast ((hmem T.1).1 T.2).1) (m316_ri_subset _ hxT))
  rw [Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  rw [m316_chi_true (by simpa using hS)] at h
  have h1 : ∀ T : Φ, m316_chi false (m316_ri T.1) = (-1) ^ dim316 T.1 := by
    intro T
    rw [m316_chi_false (m316_ri_nonempty ((hmem T.1).1 T.2).2.1), m316_span_ri]
    rfl
  simp only [h1] at h
  rw [← Finset.sum_coe_sort Φ]
  rw [← Finset.mul_sum] at h
  linarith

theorem m316_mem_faces {d : ℕ} {S T : Finset (Pt316 d)} {k : ℕ} :
    T ∈ faces316 S k ↔ T ⊆ S ∧ supporting316 S T ∧ dim316 T = k := by
  classical
  unfold faces316
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- A face of a face is a face. -/
theorem m316_face_trans {d : ℕ} {S T U : Finset (Pt316 d)} (hUT : U ⊆ T)
    (h1 : supporting316 S T) (h2 : supporting316 T U) : supporting316 S U := by
  classical
  obtain ⟨-, L, a, hL, hLT⟩ := h1
  obtain ⟨hU, M, b, hM, hMU⟩ := h2
  refine ⟨hU, ?_⟩
  -- a common positive step for the finitely many points outside `T`
  have hstep : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, x ∉ T → e * (M x - b) < a - L x := by
    have key : ∀ R : Finset (Pt316 d), (∀ x ∈ R, 0 < a - L x) →
        ∃ e : ℝ, 0 < e ∧ ∀ x ∈ R, e * (M x - b) < a - L x := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | insert y R _ ih =>
        intro hR
        obtain ⟨e, he, hR'⟩ := ih fun x hx => hR x (Finset.mem_insert_of_mem hx)
        have hy := hR y (Finset.mem_insert_self _ _)
        refine ⟨min e ((a - L y) / (2 * (|M y - b| + 1))), lt_min he (by positivity), ?_⟩
        intro x hx
        have hm1 := min_le_left e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm2 := min_le_right e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm0 : 0 < min e ((a - L y) / (2 * (|M y - b| + 1))) := lt_min he (by positivity)
        set m := min e ((a - L y) / (2 * (|M y - b| + 1)))
        rcases Finset.mem_insert.1 hx with rfl | hx
        · have h1 : m * (M x - b) ≤ m * (|M x - b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M x - b)]) hm0.le
          have h2 : m * (|M x - b| + 1) ≤ (a - L x) / 2 := by
            have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ |M x - b| + 1)
            refine this.trans (le_of_eq ?_)
            field_simp
          linarith
        · have h1 := hR' x hx
          have h3 := hR x (Finset.mem_insert_of_mem hx)
          rcases le_or_gt (M x - b) 0 with h | h
          · nlinarith
          · nlinarith
    obtain ⟨e, he, h⟩ := key (S.filter fun x => x ∉ T) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hL x hx.1
      have h2 : L x ≠ a := fun h => hx.2 ((hLT x hx.1).2 h)
      have := lt_of_le_of_ne h1 h2
      linarith)
    exact ⟨e, he, fun x hx hxT => h x (Finset.mem_filter.2 ⟨hx, hxT⟩)⟩
  obtain ⟨e, he, hstep⟩ := hstep
  refine ⟨L + e • M, a + e * b, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · have := hM x hxT
      have := (hLT x hx).1 hxT
      nlinarith
    · have := hstep x hx hxT
      nlinarith
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · rw [hMU x hxT, (hLT x hx).1 hxT]
      constructor
      · intro h; rw [h]
      · intro h
        have : e * (M x - b) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h he.ne'
        · linarith
    · have := hstep x hx hxT
      constructor
      · intro h; exact absurd (hUT h) hxT
      · intro h; nlinarith

theorem m316_dim_mono {d : ℕ} {S T : Finset (Pt316 d)} (h : S ⊆ T) : dim316 S ≤ dim316 T := by
  unfold dim316
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.2 h))

theorem m316_dim_empty {d : ℕ} : dim316 (∅ : Finset (Pt316 d)) = 0 := by
  unfold dim316
  rw [Finset.coe_empty, vectorSpan_empty, finrank_bot]

theorem m316_span_eq_of_dim_le {d : ℕ} {T S : Finset (Pt316 d)} (hTS : T ⊆ S)
    (hd : dim316 S ≤ dim316 T) :
    vectorSpan ℝ (T : Set (Pt316 d)) = vectorSpan ℝ (S : Set (Pt316 d)) :=
  Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ (Finset.coe_subset.2 hTS)) hd

/-- A functional with one value on a set vanishes on its directions. -/
theorem m316_vanish {d : ℕ} {T : Finset (Pt316 d)} {L : Pt316 d →ₗ[ℝ] ℝ} {a : ℝ}
    (h : ∀ x ∈ T, L x = a) : ∀ v ∈ vectorSpan ℝ (T : Set (Pt316 d)), L v = 0 := by
  have h1 : vectorSpan ℝ (T : Set (Pt316 d)) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    rw [map_sub, h x hx, h y hy, sub_self]
  exact fun v hv => h1 hv

/-- The only face of full dimension is the whole set. -/
theorem m316_face_full {d : ℕ} {S T : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T)
    (hd : dim316 S ≤ dim316 T) : T = S := by
  obtain ⟨⟨t, ht⟩, L, a, -, hLT⟩ := hT
  have h1 := m316_vanish fun x hx => (hLT x (hTS hx)).1 hx
  rw [m316_span_eq_of_dim_le hTS hd] at h1
  refine hTS.antisymm fun s hs => (hLT s hs).2 ?_
  have h2 := h1 _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hs) (Finset.mem_coe.2 (hTS ht)))
  rw [vsub_eq_sub, map_sub, (hLT t (hTS ht)).1 ht] at h2
  linarith

theorem m316_self_face {d : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) : supporting316 S S :=
  ⟨hS, 0, 0, by simp, by simp⟩

theorem m316_f_top {d m : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) (hd : dim316 S = m) :
    f316 S m = 1 := by
  have : faces316 S m = {S} := by
    ext T
    rw [m316_mem_faces, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact m316_face_full h1 h2 (by omega)
    · rintro rfl
      exact ⟨subset_rfl, m316_self_face hS, hd⟩
  rw [f316, this, Finset.card_singleton]

/-- Euler's relation in terms of the face numbers. -/
theorem m316_euler_f {d m : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) (hd : dim316 S = m) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * f316 S k = 1 := by
  classical
  refine Eq.trans ?_ (m316_euler hS)
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (m + 1)) (g := dim316)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ T ∈ (S.powerset.filter fun T => supporting316 S T).filter
        (fun T => dim316 T = k), (-1 : ℤ) ^ dim316 T = (-1) ^ k := fun T hT => by
      rw [(Finset.mem_filter.1 hT).2]
    have h2 : faces316 S k = (S.powerset.filter fun T => supporting316 S T).filter
        (fun T => dim316 T = k) := by
      ext T
      simp only [m316_mem_faces, Finset.mem_filter, Finset.mem_powerset, and_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm, f316, h2]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have := m316_dim_mono hT.1
    rw [Finset.mem_range]
    omega

theorem m316_nonempty_of_dim {d m : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = m + 1) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [m316_dim_empty] at hd
  omega

theorem m316_euler1 {d : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = 1) : f316 S 0 = 2 := by
  have hS := m316_nonempty_of_dim hd
  have h := m316_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m316_f_top hS hd] at h
  push_cast at h
  omega

theorem m316_euler2 {d : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = 2) : f316 S 0 = f316 S 1 := by
  have hS := m316_nonempty_of_dim hd
  have h := m316_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m316_f_top hS hd] at h
  push_cast at h
  omega

theorem m316_euler3 {d : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = 3) :
    f316 S 0 + f316 S 2 = f316 S 1 + 2 := by
  have hS := m316_nonempty_of_dim hd
  have h := m316_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m316_f_top hS hd] at h
  push_cast at h
  omega

/-- The faces of a face are the faces inside it. -/
theorem m316_faces_below {d k : ℕ} {S T U : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T) :
    U ∈ faces316 T k ↔ U ∈ faces316 S k ∧ U ⊆ T := by
  rw [m316_mem_faces, m316_mem_faces]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.trans hTS, m316_face_trans h1 hT h2, h3⟩, h1⟩
  · rintro ⟨⟨h1, ⟨h2, L, a, h4, h5⟩, h3⟩, h6⟩
    exact ⟨h6, ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩, h3⟩

open Classical in
theorem m316_card_below {d k : ℕ} {S T : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T) :
    ((faces316 S k).filter fun U => U ⊆ T).card = f316 T k := by
  rw [f316]
  congr 1
  ext U
  rw [Finset.mem_filter, m316_faces_below hTS hT]

theorem m316_incident_below {d j k : ℕ} {S T : Finset (Pt316 d)} (hT : T ∈ faces316 S j) (hkj : k < j) :
    incident316 S T k = f316 T k := by
  classical
  obtain ⟨h1, h2, h3⟩ := m316_mem_faces.1 hT
  rw [← m316_card_below h1 h2]
  unfold incident316
  congr 1
  ext U
  simp only [Finset.mem_filter]
  refine and_congr_right fun hU => ⟨fun h => h.resolve_right fun h => ?_, Or.inl⟩
  have h4 := m316_dim_mono h
  have h5 := (m316_mem_faces.1 hU).2.2
  omega

open Classical in
theorem m316_incident_above {d j k : ℕ} {S T : Finset (Pt316 d)} (hT : T ∈ faces316 S j) (hkj : j < k) :
    incident316 S T k = ((faces316 S k).filter fun U => T ⊆ U).card := by
  obtain ⟨h1, h2, h3⟩ := m316_mem_faces.1 hT
  unfold incident316
  congr 1
  ext U
  simp only [Finset.mem_filter]
  refine and_congr_right fun hU => ⟨fun h => h.resolve_left fun h => ?_, Or.inr⟩
  have h4 := m316_dim_mono h
  have h5 := (m316_mem_faces.1 hU).2.2
  omega

/-- All functionals that vanish on an edge direction are combinations of two. -/
theorem m316_two_functionals {G : Finset (Pt316 3)} (hG : dim316 G = 1) {L : Pt316 3 →ₗ[ℝ] ℝ}
    (hL0 : L ≠ 0) (hL : ∀ v ∈ vectorSpan ℝ (G : Set (Pt316 3)), L v = 0) :
    ∃ M : Pt316 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt316 3)), M v = 0) ∧
      (∀ p q : ℝ, p • L + q • M = 0 → p = 0 ∧ q = 0) ∧
      ∀ N : Pt316 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt316 3)), N v = 0) →
        ∃ p q : ℝ, N = p • L + q • M := by
  set V := vectorSpan ℝ (G : Set (Pt316 3)) with hV
  set W : Submodule ℝ (Module.Dual ℝ (Pt316 3)) := V.dualAnnihilator with hW
  have hmem : ∀ N : Pt316 3 →ₗ[ℝ] ℝ, N ∈ W ↔ ∀ v ∈ V, N v = 0 := fun N =>
    Submodule.mem_dualAnnihilator N
  have h1 : Module.finrank ℝ V + Module.finrank ℝ W = 3 :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans (Module.finrank_fin_fun ℝ)
  have h2 : Module.finrank ℝ V = 1 := hG
  have h4 : Module.finrank ℝ W = 2 := by omega
  have hLW : L ∈ W := (hmem L).2 hL
  have hne : (⟨L, hLW⟩ : W) ≠ 0 := fun h => hL0 (congrArg Subtype.val h)
  have h5 : 1 < Module.finrank ℝ W := by omega
  obtain ⟨M, hM⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := W) h5 hne
  refine ⟨M.1, (hmem _).1 M.2, ?_, ?_⟩
  · intro p q h
    exact LinearIndependent.pair_iff.1 hM p q (Subtype.ext h)
  · intro N hN
    have h5 := hM.span_eq_top_of_card_eq_finrank (by simp [h4])
    have h6 : (⟨N, (hmem N).2 hN⟩ : W) ∈ Submodule.span ℝ (Set.range ![⟨L, hLW⟩, M]) := by
      rw [h5]
      trivial
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h6
    obtain ⟨p, q, h7⟩ := h6
    exact ⟨p, q, (congrArg Subtype.val h7).symm⟩

open Classical in
/-- An edge of a three-dimensional polytope is on exactly two facets. -/
theorem m316_two_facets {S G : Finset (Pt316 3)} (hS : dim316 S = 3) (hG : G ∈ faces316 S 1) :
    ((faces316 S 2).filter fun F => G ⊆ F).card = 2 := by
  obtain ⟨hGS, ⟨⟨g, hg⟩, L, a, hL, hLG⟩, hGd⟩ := m316_mem_faces.1 hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  -- a functional with one value on `S` is zero
  have htop : vectorSpan ℝ (S : Set (Pt316 3)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hS)
  have hzero : ∀ N : Pt316 3 →ₗ[ℝ] ℝ, (∀ s ∈ S, N s = N g) → N = 0 := by
    intro N hN
    have h1 := m316_vanish hN
    rw [htop] at h1
    exact LinearMap.ext fun v => h1 v trivial
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h1 : G = S := by
      refine hGS.antisymm fun s hs => (hLG s hs).2 ?_
      rw [← hLg]
      rfl
    rw [h1] at hGd
    omega
  obtain ⟨M, hM, hind, hall⟩ := m316_two_functionals hGd hL0
    (m316_vanish fun x hx => (hLG x (hGS hx)).1 hx)
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 := hM _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [vsub_eq_sub, map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt316 3 → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m316_dim_mono h
    omega
  obtain ⟨u, hu, humax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hu hl
  -- the face given by a supporting slope
  set F : ℝ → Finset (Pt316 3) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  -- not all slopes agree
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : M + c • L = 0 := by
      refine hzero _ fun s hs => ?_
      rw [← h] at hs
      obtain ⟨hs, h2 | h2⟩ := (hmemF c s).1 hs
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s h2, (hLG s hs).1 h2, hLg]
      · by_cases hsG : s ∈ G
        · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s hsG, (hLG s hs).1 hsG, hLg]
        · have h3 := hrs s hs hsG
          rw [h2] at h3
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
          linarith
    have h2 := hind c 1 (by rw [one_smul, add_comm]; exact h1)
    exact one_ne_zero h2.2
  have hsupp : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) → F c ∈ faces316 S 2 := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    have hsup : supporting316 S (F c) := by
      refine ⟨⟨g, hGF c hg⟩, ?_⟩
      rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    refine m316_mem_faces.2 ⟨hFS c, hsup, ?_⟩
    have h1 : dim316 (F c) < 3 := by
      by_contra h
      exact hFne c (m316_face_full (hFS c) hsup (by omega))
    have h2 : 1 < dim316 (F c) := by
      by_contra h
      have h3 := m316_span_eq_of_dim_le (hGF c) (by omega)
      have h4 := m316_vanish fun x hx => (hLG x (hGS hx)).1 hx
      rw [h3] at h4
      have h5 := h4 _ (vsub_mem_vectorSpan ℝ
        (Finset.mem_coe.2 ((hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩)) (Finset.mem_coe.2 (hGF c hg)))
      rw [vsub_eq_sub, map_sub, hLg] at h5
      exact hs₀G ((hLG s₀ hs₀).2 (by linarith))
    omega
  have hu' : ∀ s ∈ S, s ∉ G → r s ≤ r u := fun s hs hsG =>
    humax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hFu := hsupp (r u) ⟨u, hu.1, hu.2, rfl⟩ (Or.inl hu')
  have hFl := hsupp (r l) ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl')
  have hul : r u ≠ r l := by
    intro h
    refine hFne (r u) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
    by_cases hsG : s ∈ G
    · exact Or.inl hsG
    · exact Or.inr (le_antisymm (hu' s hs hsG) (h ▸ hl' s hs hsG))
  have hFul : F (r u) ≠ F (r l) := by
    intro h
    have h1 : u ∈ F (r u) := (hmemF _ u).2 ⟨hu.1, Or.inr rfl⟩
    rw [h] at h1
    rcases ((hmemF _ u).1 h1).2 with h2 | h2
    · exact hu.2 h2
    · exact hul h2
  have hkey : (faces316 S 2).filter (fun F => G ⊆ F) = {F (r u), F (r l)} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hGT⟩
      obtain ⟨hTS, ⟨-, N, b, hN, hNT⟩, hTd⟩ := m316_mem_faces.1 hT
      have hNG : ∀ x ∈ G, N x = b := fun x hx => (hNT x (hGS hx)).1 (hGT hx)
      obtain ⟨p, q, hpq⟩ := hall N (m316_vanish hNG)
      have hNs : ∀ s ∈ S, s ∉ G → N s - b = (q * r s - p) * (a - L s) := by
        intro s hs hsG
        have h1 := hrs s hs hsG
        rw [← hNG g hg, hpq]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
        linear_combination q * h1
      have hle : ∀ s ∈ S, s ∉ G → q * r s ≤ p := by
        intro s hs hsG
        have h1 := hNs s hs hsG
        have h2 := hN s hs
        have h3 := hpos s hs hsG
        by_contra h
        push Not at h
        have := mul_pos (sub_pos.2 h) h3
        linarith
      have hiff : ∀ s ∈ S, s ∉ G → (s ∈ T ↔ q * r s = p) := by
        intro s hs hsG
        rw [hNT s hs]
        have h1 := hNs s hs hsG
        have h3 := hpos s hs hsG
        constructor
        · intro h
          rw [h, sub_self] at h1
          rcases mul_eq_zero.1 h1.symm with h4 | h4 <;> linarith
        · intro h
          rw [h, sub_self, zero_mul] at h1
          linarith
      -- `T` has a point outside `G`
      obtain ⟨s₀, hs₀T, hs₀G⟩ : ∃ s ∈ T, s ∉ G := by
        by_contra h
        push Not at h
        have := m316_dim_mono (show T ⊆ G from h)
        omega
      have hs₀S := hTS hs₀T
      have hs₀ := (hiff s₀ hs₀S hs₀G).1 hs₀T
      have hTF : q ≠ 0 → T = F (r s₀) := by
        intro hq
        ext s
        rw [hmemF]
        by_cases hsG : s ∈ G
        · simp [hsG, hGT hsG, hGS hsG]
        · constructor
          · intro hs
            refine ⟨hTS hs, Or.inr (mul_left_cancel₀ hq ?_)⟩
            rw [(hiff s (hTS hs) hsG).1 hs, hs₀]
          · rintro ⟨hs, h⟩
            refine (hiff s hs hsG).2 ?_
            rw [h.resolve_left hsG, hs₀]
      rcases lt_trichotomy q 0 with hq | hq | hq
      · right
        rw [hTF hq.ne]
        congr 1
        refine le_antisymm ?_ (hl' s₀ hs₀S hs₀G)
        have h1 := hle l hl.1 hl.2
        by_contra h
        push Not at h
        nlinarith
      · exfalso
        have hp : p = 0 := by rw [← hs₀, hq, zero_mul]
        have h1 : T = S := by
          refine hTS.antisymm fun s hs => ?_
          by_cases hsG : s ∈ G
          · exact hGT hsG
          · exact (hiff s hs hsG).2 (by rw [hq, hp, zero_mul])
        rw [h1] at hTd
        omega
      · left
        rw [hTF hq.ne']
        congr 1
        refine le_antisymm (hu' s₀ hs₀S hs₀G) ?_
        have h1 := hle u hu.1 hu.2
        by_contra h
        push Not at h
        nlinarith
    · rintro (rfl | rfl)
      · exact ⟨hFu, hGF _⟩
      · exact ⟨hFl, hGF _⟩
  rw [hkey, Finset.card_pair hFul]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro S hS
  have h3 := m316_euler3 hS
  constructor
  · intro h
    -- count pairs of an edge and a facet
    have h1 := Finset.card_mul_eq_card_mul (s := faces316 S 2) (t := faces316 S 1)
      (fun F G : Finset (Pt316 3) => G ⊆ F) (m := 3) (n := 2)
      (by
        intro F hF
        obtain ⟨hFS, hFs, hFd⟩ := m316_mem_faces.1 hF
        have h4 := h F hF
        rw [m316_incident_below hF (by omega), m316_euler2 hFd, ← m316_card_below hFS hFs] at h4
        exact h4)
      (fun G hG => by
        convert m316_two_facets hS hG using 2
        ext F
        simp [Finset.bipartiteBelow])
    change f316 S 2 * 3 = f316 S 1 * 2 at h1
    omega
  · intro h
    -- count pairs of a vertex and an edge
    have h1 := Finset.card_mul_eq_card_mul (s := faces316 S 0) (t := faces316 S 1)
      (fun V G : Finset (Pt316 3) => V ⊆ G) (m := 3) (n := 2)
      (by
        intro V hV
        have h4 := h V hV
        rw [m316_incident_above hV (by omega)] at h4
        exact h4)
      (by
        intro G hG
        obtain ⟨hGS, hGs, hGd⟩ := m316_mem_faces.1 hG
        have h4 := m316_euler1 hGd
        rw [← m316_card_below hGS hGs] at h4
        exact h4)
    change f316 S 0 * 3 = f316 S 1 * 2 at h1
    omega
