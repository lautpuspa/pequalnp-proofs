import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_245.SymmetricCuts

variable {α : Type*} [DecidableEq α]

structure Model (E : Finset α) (f : Finset α → ℤ) : Prop where
  empty : f ∅ = 0
  symmetric : ∀ S ⊆ E, f (E \ S) = f S
  submodular : ∀ S ⊆ E, ∀ T ⊆ E, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

def shifted (A : Finset α) (f : Finset α → ℤ) (S : Finset α) : ℤ :=
  f S + f (A \ S) - f A

theorem restrict {E A : Finset α} {f : Finset α → ℤ}
    (h : Model E f) (hA : A ⊆ E) : Model A (shifted A f) := by
  constructor
  · simp [shifted, h.empty]
  · intro S hS
    have hh : A \ (A \ S) = S := by
      ext x
      have hs : x ∈ S → x ∈ A := fun hm => hS hm
      simp only [Finset.mem_sdiff]
      tauto
    simp only [shifted, hh]
    ring
  · intro S hS T hT
    have b1 := h.submodular S (hS.trans hA) T (hT.trans hA)
    have b2 := h.submodular (A \ S) (Finset.sdiff_subset.trans hA)
      (A \ T) (Finset.sdiff_subset.trans hA)
    have u : A \ (S ∪ T) = (A \ S) ∩ (A \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    have i : A \ (S ∩ T) = (A \ S) ∪ (A \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    simp only [shifted, u, i]
    linarith

theorem split_lower {E A S : Finset α} {f : Finset α → ℤ}
    (h : Model E f) (hA : A ⊆ E) (hS : S ⊆ E) :
    2 * f S ≤ shifted A f (S ∩ A) + shifted (E \ A) f (S ∩ (E \ A)) + 2 * f A := by
  let B := E \ A
  have hB : B ⊆ E := Finset.sdiff_subset
  have hBval : f B = f A := h.symmetric A hA
  have hu (T : Finset α) (hT : T ⊆ E) : (T ∩ A) ∪ (T ∩ B) = T := by
    ext x
    have hmem := @hT x
    simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd (T : Finset α) : (T ∩ A) ∩ (T ∩ B) = ∅ := by
    ext x
    simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
    tauto
  have bound (T : Finset α) (hT : T ⊆ E) : f T ≤ f (T ∩ A) + f (T ∩ B) := by
    have hs := h.submodular (T ∩ A) (Finset.inter_subset_left.trans hT)
      (T ∩ B) (Finset.inter_subset_left.trans hT)
    simpa [hu T hT, hd T, h.empty] using hs
  have cA : (E \ S) ∩ A = A \ (S ∩ A) := by
    ext x
    have ha := @hA x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have cB : (E \ S) ∩ B = B \ (S ∩ B) := by
    ext x
    have hb := @hB x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have b1 := bound S hS
  have b2 := bound (E \ S) Finset.sdiff_subset
  rw [cA, cB, h.symmetric S hS] at b2
  change 2 * f S ≤ shifted A f (S ∩ A) + shifted B f (S ∩ B) + 2 * f A
  unfold shifted
  linarith

theorem split_upper {E A T : Finset α} {f : Finset α → ℤ}
    (h : Model E f) (hA : A ⊆ E) (hT : T ⊆ E) :
    shifted A f (T ∩ A) + shifted (E \ A) f (T ∩ (E \ A)) ≤ 2 * f T := by
  let B := E \ A
  have hB : B ⊆ E := Finset.sdiff_subset
  have hBval : f B = f A := h.symmetric A hA
  have c1 : E \ (T ∪ A) = B \ (T ∩ B) := by
    ext x
    simp only [B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have c2 : E \ (T ∪ B) = A \ (T ∩ A) := by
    ext x
    have ha := @hA x
    simp only [B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have b1 := h.submodular T hT A hA
  have b2 := h.submodular T hT B hB
  rw [← h.symmetric (T ∪ A) (Finset.union_subset hT hA), c1] at b1
  rw [← h.symmetric (T ∪ B) (Finset.union_subset hT hB), c2] at b2
  change shifted A f (T ∩ A) + shifted B f (T ∩ B) ≤ 2 * f T
  unfold shifted
  linarith

theorem cut_le_coordinate_sum {ι : Type*} [DecidableEq ι]
    (p : ι → α → Bool) (C : Finset ι) (E : Finset α) (f : Finset α → ℤ)
    (h : Model E f)
    (sep : ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ C, p i x = p i y) → x = y)
    (S : Finset α) (hS : S ⊆ E) :
    f S ≤ ∑ i ∈ C, f (E.filter fun x => p i x = true) := by
  classical
  induction C using Finset.induction_on generalizing E f S with
  | empty =>
    rw [Finset.sum_empty]
    by_cases he : S = ∅
    · rw [he, h.empty]
    have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨x, hx⟩ := hs
    have ey : E ⊆ S := by
      intro y hy
      have yx := sep y hy x (hS hx) (by simp)
      exact yx.symm ▸ hx
    have heq : S = E := Finset.Subset.antisymm hS ey
    rw [heq, ← h.symmetric E (Finset.Subset.refl E)]
    simp [h.empty]
  | @insert j C hj ih =>
    let A := E.filter (fun x => p j x = true)
    let B := E \ A
    have hA : A ⊆ E := Finset.filter_subset _ _
    have hB : B ⊆ E := Finset.sdiff_subset
    have sepA : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ C, p i x = p i y) → x = y := by
      intro x hx y hy eqs
      apply sep x (hA hx) y (hA hy)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      · exact eqs i hi
    have not_true_in_B (x : α) (hx : x ∈ B) : p j x = false := by
      cases hpx : p j x
      · rfl
      exact False.elim ((Finset.mem_sdiff.mp hx).2
        (Finset.mem_filter.mpr ⟨hB hx, hpx⟩))
    have sepB : ∀ x ∈ B, ∀ y ∈ B, (∀ i ∈ C, p i x = p i y) → x = y := by
      intro x hx y hy eqs
      apply sep x (hB hx) y (hB hy)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (not_true_in_B x hx).trans (not_true_in_B y hy).symm
      · exact eqs i hi
    have selectA (i : ι) : (E.filter fun x => p i x = true) ∩ A =
        A.filter (fun x => p i x = true) := by
      ext x
      have hx := @hA x
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    have selectB (i : ι) : (E.filter fun x => p i x = true) ∩ B =
        B.filter (fun x => p i x = true) := by
      ext x
      have hx := @hB x
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    have left := ih A (shifted A f) (restrict h hA) sepA (S ∩ A) Finset.inter_subset_right
    have right := ih B (shifted B f) (restrict h hB) sepB (S ∩ B) Finset.inter_subset_right
    have compare (i : ι) :
        shifted A f (A.filter fun x => p i x = true) +
        shifted B f (B.filter fun x => p i x = true) ≤
        2 * f (E.filter fun x => p i x = true) := by
      have b := split_upper h hA (T := E.filter fun x => p i x = true)
        (Finset.filter_subset _ _)
      change shifted A f (_ ∩ A) + shifted B f (_ ∩ B) ≤ _ at b
      rwa [selectA, selectB] at b
    have total := Finset.sum_le_sum (s := C) (fun i _ => compare i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at total
    have bound := split_lower h hA hS
    change 2 * f S ≤ shifted A f (S ∩ A) + shifted B f (S ∩ B) + 2 * f A at bound
    rw [Finset.sum_insert hj]
    change f S ≤ f A + _
    linarith

theorem finrank_projection_gap {F V W : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    (p : V →ₗ[F] W) {S T : Submodule F V} (hst : S ≤ T) :
    Module.finrank F S + Module.finrank F (T.map p) ≤
      Module.finrank F T + Module.finrank F (S.map p) := by
  let pS := p.comp S.subtype
  let pT := p.comp T.subtype
  let lift : pS.ker →ₗ[F] pT.ker :=
    ((Submodule.inclusion hst).comp pS.ker.subtype).codRestrict pT.ker (by
      intro x
      have hx := x.property
      rw [LinearMap.mem_ker] at hx ⊢
      exact hx)
  have lift_inj : Function.Injective lift := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : pT.ker => a.val.val) h
  have le_ker := LinearMap.finrank_le_finrank_of_injective lift_inj
  have hrS : pS.range = S.map p := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Submodule.mem_map.mpr ⟨y.val,y.property,rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨y, hy⟩,rfl⟩
  have hrT : pT.range = T.map p := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Submodule.mem_map.mpr ⟨y.val,y.property,rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨y, hy⟩,rfl⟩
  have hs := pS.finrank_range_add_finrank_ker
  have ht := pT.finrank_range_add_finrank_ker
  rw [hrS] at hs
  rw [hrT] at ht
  omega

end PEqualNP.Outside.L_clb_245.SymmetricCuts

namespace PEqualNP.Outside.L_clb_245.MatrixCutRanks

variable {α F : Type*} [DecidableEq α] [Fintype α] [Field F]

noncomputable def subRank (A : Matrix α α F) (R C : Finset α) : ℕ :=
  (A.submatrix (fun i : ↥R => i.val) (fun j : ↥C => j.val)).rank

def rowSpan (A : Matrix α α F) (R C : Finset α) : Submodule F (↥C → F) :=
  Submodule.span F (Set.range fun i : ↥R => fun j : ↥C => A i.val j.val)

theorem rank_rows (A : Matrix α α F) (R C : Finset α) :
    subRank A R C = Module.finrank F (rowSpan A R C) :=
  Matrix.rank_eq_finrank_span_row _

theorem rank_trans (A : Matrix α α F) (R C : Finset α) :
    subRank A.transpose R C = subRank A C R := by
  unfold subRank
  exact Matrix.rank_transpose (A.submatrix (fun i : ↥C => i.val) (fun j : ↥R => j.val))

theorem rows_le (A : Matrix α α F) {R T C : Finset α} (h : R ⊆ T) :
    rowSpan A R C ≤ rowSpan A T C := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, h i.property⟩, rfl⟩

theorem rows_union (A : Matrix α α F) (R T C : Finset α) :
    rowSpan A (R ∪ T) C = rowSpan A R C ⊔ rowSpan A T C := by
  unfold rowSpan
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rcases Finset.mem_union.mp i.property with hi | hi
    · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨i.val, Finset.mem_union_left T i.property⟩, rfl⟩
    · exact ⟨⟨i.val, Finset.mem_union_right R i.property⟩, rfl⟩

theorem rank_row_submod (A : Matrix α α F) (R T C : Finset α) :
    subRank A (R ∪ T) C + subRank A (R ∩ T) C ≤ subRank A R C + subRank A T C := by
  simp only [rank_rows]
  have hU := congrArg (fun M : Submodule F (↥C → F) => Module.finrank F ↥M)
    (rows_union A R T C)
  rw [hU]
  rw [← Submodule.finrank_sup_add_finrank_inf_eq (rowSpan A R C) (rowSpan A T C)]
  apply Nat.add_le_add_left
  exact Submodule.finrank_mono (le_inf (rows_le A Finset.inter_subset_left)
    (rows_le A Finset.inter_subset_right))

theorem rank_col_submod (A : Matrix α α F) (R C D : Finset α) :
    subRank A R (C ∪ D) + subRank A R (C ∩ D) ≤ subRank A R C + subRank A R D := by
  simpa only [rank_trans] using rank_row_submod A.transpose C D R

theorem rank_gap (A : Matrix α α F) {R T C D : Finset α} (hRT : R ⊆ T) (hCD : C ⊆ D) :
    subRank A R D + subRank A T C ≤ subRank A T D + subRank A R C := by
  let proj : (↥D → F) →ₗ[F] (↥C → F) :=
    LinearMap.funLeft F F (fun j : ↥C => (⟨j.val, hCD j.property⟩ : ↥D))
  have ranges (S : Finset α) : (rowSpan A S D).map proj = rowSpan A S C := by
    unfold rowSpan
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(fun j : ↥D => A i.val j.val), ⟨i, rfl⟩, rfl⟩
  have h := PEqualNP.Outside.L_clb_245.SymmetricCuts.finrank_projection_gap proj (rows_le (C := D) A hRT)
  have rt := congrArg (fun M : Submodule F (↥C → F) => Module.finrank F ↥M) (ranges T)
  have rr := congrArg (fun M : Submodule F (↥C → F) => Module.finrank F ↥M) (ranges R)
  rw [rt, rr] at h
  simpa only [rank_rows] using h

theorem rank_empty_right (A : Matrix α α F) (R : Finset α) : subRank A R ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [rank_rows]
  simpa using (Submodule.finrank_le (rowSpan A R ∅))

theorem rank_empty_left (A : Matrix α α F) (C : Finset α) : subRank A ∅ C = 0 := by
  rw [← rank_trans]
  exact rank_empty_right A.transpose C

noncomputable def cut (A : Matrix α α F) (E S : Finset α) : ℤ :=
  subRank A S (E \ S)

theorem submodular_cut (A : Matrix α α F) (E S T : Finset α) :
    cut A E (S ∪ T) + cut A E (S ∩ T) ≤ cut A E S + cut A E T := by
  let W := S ∩ T
  let Z := E \ (S ∪ T)
  let C := E \ S
  let D := E \ T
  have hc : Z ⊆ C := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx'.1, fun h => hx'.2 (Finset.mem_union_left T h)⟩
  have hd : Z ⊆ D := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx'.1, fun h => hx'.2 (Finset.mem_union_right S h)⟩
  have eq1 : C ∩ D = Z := by
    ext x
    simp only [C,D,Z,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
    tauto
  have eq2 : C ∪ D = E \ W := by
    ext x
    simp only [C,D,W,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have s1 := rank_gap A (R := W) (T := S) Finset.inter_subset_left hc
  have s2 := rank_gap A (R := W) (T := T) Finset.inter_subset_right hd
  have hRow := rank_row_submod A S T Z
  have hCol := rank_col_submod A W C D
  rw [eq1, eq2] at hCol
  change subRank A (S ∪ T) Z + subRank A W Z ≤ _ at hRow
  change (subRank A (S ∪ T) Z : ℤ) + (subRank A W (E \ W) : ℤ) ≤
    (subRank A S C : ℤ) + (subRank A T D : ℤ)
  omega

noncomputable def symCut (A : Matrix α α F) (E S : Finset α) : ℤ :=
  cut A E S + cut A E (E \ S)

theorem sym_model (A : Matrix α α F) (E : Finset α) : PEqualNP.Outside.L_clb_245.SymmetricCuts.Model E (symCut A E) := by
  constructor
  · simp [symCut, cut, rank_empty_left, rank_empty_right]
  · intro S hS
    have double : E \ (E \ S) = S := by
      ext x
      have hx := @hS x
      simp only [Finset.mem_sdiff]
      tauto
    simp only [symCut, double]
    ring
  · intro S hS T hT
    have deMorganI : E \ (S ∩ T) = (E \ S) ∪ (E \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      tauto
    have deMorganU : E \ (S ∪ T) = (E \ S) ∩ (E \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      tauto
    have h1 := submodular_cut A E S T
    have h2 := submodular_cut A E (E \ S) (E \ T)
    simp only [symCut, deMorganI, deMorganU]
    linarith

theorem coordinate (N : ℕ) (E : Finset (Fin N → Bool)) (A : Matrix (Fin N → Bool) (Fin N → Bool) F)
    (S : Finset (Fin N → Bool)) (hS : S ⊆ E) :
    subRank A S (E \ S) + subRank A (E \ S) (E \ (E \ S)) ≤
    ∑ i : Fin N, (subRank A (E.filter fun x => x i = true) (E \ E.filter fun x => x i = true) +
      subRank A (E \ E.filter fun x => x i = true) (E \ (E \ E.filter fun x => x i = true))) := by
  have h := PEqualNP.Outside.L_clb_245.SymmetricCuts.cut_le_coordinate_sum (fun i (x : Fin N → Bool) => x i)
    Finset.univ E (symCut A E) (sym_model A E)
    (fun x _ y _ same => funext fun i => same i (Finset.mem_univ i)) S hS
  simp only [symCut, cut] at h
  exact_mod_cast h

end PEqualNP.Outside.L_clb_245.MatrixCutRanks


theorem PEqualNP.Outside.L_clb_245 : ∀ (F : Type) [Field F] (N : ℕ) (X : Finset (Fin N → Bool)) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (S : Finset (Fin N → Bool)), S ⊆ X → let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun i => X.filter (fun x => x i = true); lam S + lam (X \ S) ≤ Finset.univ.sum (fun i : Fin N => lam (Xi i) + lam (X \ Xi i)) := by
  intro F field N X A S hS
  exact PEqualNP.Outside.L_clb_245.MatrixCutRanks.coordinate N X A S hS
