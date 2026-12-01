import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120108

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and,[1,6]⟩,⟨.or,[2,9]⟩,⟨.not,[9]⟩,⟨.or,[3,4]⟩,⟨.or,[12,13]⟩,⟨.and,[11,14]⟩,⟨.or,[10,15]⟩,⟨.or,[5,16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120108

theorem PEqualNP.Outside.L_meta_120108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398305 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120108.witness, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_120108.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
