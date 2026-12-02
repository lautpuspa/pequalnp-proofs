import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_239_aux

def edge {n : ℕ} (f : Fin (n * (n - 1) / 2) → Bool) (i j : Fin n) : Prop :=
  (List.ofFn f).getD (j.val * (j.val - 1) / 2 + i.val) false = true

def clique {n : ℕ} (f : Fin (n * (n - 1) / 2) → Bool) (m : ℕ) : Prop :=
  ∃ K : Finset (Fin n), K.card = m ∧ ∀ i ∈ K, ∀ j ∈ K, i < j → edge f i j

theorem gap {v w L k s : ℕ} (B : Fin L → Fin w → Fin v) (t : Fin L)
    (h x : Fin (v * (v - 1) / 2) → Bool) (y : Fin (w * (w - 1) / 2) → Bool)
    (_ : 1 ≤ s) (_ : s < k)
    (ordered : ∀ u : Fin L, StrictMono (B u))
    (disjoint : ∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin w,
      a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False)
    (localFree : ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s →
      (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) →
      (∀ z ∈ S, ∃ u : Fin L, u < t ∧ ∃ c₁ c₂ : Fin w, B u c₁ = B t a ∧ B u c₂ = z) →
      (∀ z ∈ S, ∃ u : Fin L, u < t ∧ ∃ c₁ c₂ : Fin w, B u c₁ = B t b ∧ B u c₂ = z) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
        ∃ u : Fin L, u < t ∧ ∃ c₁ c₂ : Fin w, B u c₁ = z₁ ∧ B u c₂ = z₂) → False)
    (oldBlock : ∀ i j : Fin v, i < j → edge h i j →
      ∃ u : Fin L, u < t ∧ ∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j)
    (oldFree : ¬ clique h k)
    (newEdges : ∀ a b : Fin w, a < b → edge y a b → edge x (B t a) (B t b))
    (classify : ∀ i j : Fin v, i < j → edge x i j → edge h i j ∨
      ∃ a b : Fin w, a < b ∧ B t a = i ∧ B t b = j ∧ edge y a b) :
    (clique y k → clique x k) ∧ (clique x k → clique y (k - s + 1)) := by
  classical
  have ht : StrictMono (B t) := ordered t
  have hinj : Function.Injective (B t) := ht.injective
  constructor
  · rintro ⟨K, hcard, hK⟩
    refine ⟨K.image (B t), ?_, ?_⟩
    · rwa [Finset.card_image_of_injective _ hinj]
    · intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have hab : a < b := ht.lt_iff_lt.mp hij
      exact newEdges a b hab (hK a ha b hb hab)
  · rintro ⟨K, hcard, hK⟩
    let inner := K.filter (fun z => z ∈ Set.range (B t))
    let outer := K.filter (fun z => z ∉ Set.range (B t))
    have hpart : inner.card + outer.card = k := by
      rw [← hcard]
      exact Finset.card_filter_add_card_filter_not (s := K) (fun z => z ∈ Set.range (B t))
    have outsideEdge (i : Fin v) (hi : i ∈ K) (j : Fin v) (hj : j ∈ K)
        (hij : i < j) (hout : i ∉ Set.range (B t) ∨ j ∉ Set.range (B t)) : edge h i j := by
      rcases classify i j hij (hK i hi j hj hij) with hprev | ⟨a, b, _, ha, hb, _⟩
      · exact hprev
      · exact False.elim (hout.elim (fun h => h ⟨a, ha⟩) (fun h => h ⟨b, hb⟩))
    have earlier (i : Fin v) (hi : i ∈ K) (j : Fin v) (hj : j ∈ K) (hne : i ≠ j)
        (hout : i ∉ Set.range (B t) ∨ j ∉ Set.range (B t)) :
        ∃ u : Fin L, u < t ∧ ∃ a b : Fin w, B u a = i ∧ B u b = j := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact oldBlock i j hij (outsideEdge i hi j hj hij hout)
      · obtain ⟨u, hu, b, a, hb, ha⟩ :=
          oldBlock j i hji (outsideEdge j hj i hi hji hout.symm)
        exact ⟨u, hu, a, b, ha, hb⟩
    have hTwo : 2 ≤ inner.card := by
      by_contra! hSmall
      apply oldFree
      refine ⟨K, hcard, ?_⟩
      intro i hi j hj hij
      refine outsideEdge i hi j hj hij ?_
      by_contra! hBoth
      have hin : i ∈ inner := Finset.mem_filter.mpr ⟨hi, hBoth.1⟩
      have hjn : j ∈ inner := Finset.mem_filter.mpr ⟨hj, hBoth.2⟩
      have hge : 2 ≤ inner.card := Finset.one_lt_card.mpr ⟨i, hin, j, hjn, ne_of_lt hij⟩
      omega
    have hSmallOuter : outer.card < s := by
      by_contra! hBig
      obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hBig
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hTwo
      obtain ⟨hiK, a, ha⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjK, b, hb⟩ := Finset.mem_filter.mp hj
      have hab : a ≠ b := fun he => hij (ha.symm.trans (he ▸ hb))
      subst i
      subst j
      have hout (z : Fin v) (hz : z ∈ S) : z ∈ K ∧ z ∉ Set.range (B t) :=
        Finset.mem_filter.mp (hS hz)
      apply localFree a b hab S hScard
      · exact fun z hz c hc => (hout z hz).2 ⟨c, hc⟩
      · intro z hz
        exact earlier (B t a) hiK z (hout z hz).1
          (fun he => (hout z hz).2 ⟨a, he⟩) (Or.inr (hout z hz).2)
      · intro z hz
        exact earlier (B t b) hjK z (hout z hz).1
          (fun he => (hout z hz).2 ⟨b, he⟩) (Or.inr (hout z hz).2)
      · intro z hz z' hz' hne
        exact earlier z (hout z hz).1 z' (hout z' hz').1 hne (Or.inl (hout z hz).2)
    let pre := Finset.univ.filter (fun a : Fin w => B t a ∈ K)
    have hImage : pre.image (B t) = inner := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, ⟨a, rfl⟩⟩
      · intro hz
        obtain ⟨hzK, a, rfl⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hzK⟩, rfl⟩
    have hpre : pre.card = inner.card := by
      rw [← hImage, Finset.card_image_of_injective _ hinj]
    have hsize : k - s + 1 ≤ pre.card := by omega
    obtain ⟨Q, hQ, hQcard⟩ := Finset.exists_subset_card_eq hsize
    refine ⟨Q, hQcard, ?_⟩
    intro a ha b hb hab
    have haK : B t a ∈ K := (Finset.mem_filter.mp (hQ ha)).2
    have hbK : B t b ∈ K := (Finset.mem_filter.mp (hQ hb)).2
    have hB : B t a < B t b := ht hab
    rcases classify _ _ hB (hK _ haK _ hbK hB) with hprev | ⟨c, d, _, hc, hd, hy⟩
    · obtain ⟨u, hu, c, d, hc, hd⟩ := oldBlock _ _ hB hprev
      exact False.elim (disjoint t u (ne_of_gt hu) a b c d (ne_of_lt hab) hc.symm hd.symm)
    · have hc' := hinj hc
      have hd' := hinj hd
      subst c
      subst d
      exact hy

end PEqualNP.Outside.L_clb_239_aux



theorem PEqualNP.Outside.L_clb_239 : ∀ (v w L k s : ℕ) (B : Fin L → Fin w → Fin v) (t : Fin L) (h x : Fin (v * (v - 1) / 2) → Bool) (y : Fin (w * (w - 1) / 2) → Bool), 1 ≤ s → s < k → (∀ u : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) → (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) → (∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₁ c₁ = B t a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₂ c₁ = B t b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j)) → (¬ ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → (∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true → (List.ofFn x).getD ((B t b : ℕ) * ((B t b : ℕ) - 1) / 2 + (B t a : ℕ)) false = true) → (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → (List.ofFn h).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ∨ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧ (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ((∃ K : Finset (Fin w), K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) → ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧ ((∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ a ∈ K, ∀ b ∈ K, (a : ℕ) < (b : ℕ) → (List.ofFn y).getD ((b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)) false = true) := by
  intro v w L k s B t h x y hs hsk ordered disjoint localFree oldBlock oldFree newEdges classify
  exact PEqualNP.Outside.L_clb_239_aux.gap B t h x y hs hsk
    (fun u _ _ hab => ordered u _ _ hab) disjoint localFree oldBlock oldFree newEdges classify
