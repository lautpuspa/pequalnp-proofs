import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123365

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and,[8,4]⟩,⟨.not,[4]⟩,⟨.not,[3]⟩,⟨.and,[7,12]⟩,⟨.or,[9,13]⟩,⟨.and,[11,14]⟩,⟨.or,[10,15]⟩,⟨.not,[16]⟩], 17⟩

end PEqualNP.Outside.L_meta_123365

theorem PEqualNP.Outside.L_meta_123365 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_123365.witness, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_123365.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
