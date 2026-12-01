import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

theorem PEqualNP.Outside.L_lib_3836 : ¬ (
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 12, 14, 17, 18, 19, 20, 22, 41, 43, 44, 45, 46, 49, 51, 53, 60, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel) := by
  intro h
  let x : Fin 6 → Bool := fun i => (0 : Nat).testBit i.val
  let code (p : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if p i then 2 ^ i.val else 0
  let coeff (p : Fin 6 → Bool) : ZMod 2 :=
    if code p = 1 ∨ code p = 2 then 1 else if code p = 3 then -1 else 0
  have outside : x ∉ (Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 12, 14, 17, 18, 19, 20, 22, 41, 43, 44, 45, 46, 49, 51, 53, 60, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1)) : Finset (Fin 6 → Bool)) := by decide +kernel
  apply outside
  rw [← h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr
  exact ⟨Finset.mem_univ _, coeff, by decide +kernel, by decide +kernel⟩
