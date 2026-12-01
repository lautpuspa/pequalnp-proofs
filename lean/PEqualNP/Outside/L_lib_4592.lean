import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

theorem PEqualNP.Outside.L_lib_4592 : ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 5 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 8, 9, 10, 12, 19, 21, 22, 23, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 3 rel) := by
  intro h
  let x : Fin 5 → Bool := fun i => (18 : Nat).testBit i.val
  let code (p : Fin 5 → Bool) : Nat := ∑ i : Fin 5, if p i then 2 ^ i.val else 0
  let coeff (p : Fin 5 → Bool) : ZMod 3 :=
    if code p = 0 ∨ code p = 19 then 1 else if code p = 1 then -1 else 0
  have outside : x ∉ (Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 8, 9, 10, 12, 19, 21, 22, 23, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1)) : Finset (Fin 5 → Bool)) := by decide +kernel
  apply outside
  rw [h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr
  exact ⟨Finset.mem_univ _, coeff, by decide +kernel, by decide +kernel⟩
