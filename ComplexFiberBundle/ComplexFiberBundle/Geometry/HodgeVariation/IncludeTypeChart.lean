import ComplexFiberBundle.Geometry.HodgeVariation.SaturatedComponents

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000



namespace GeometricChart
variable {Δ : Type*} {D : Δ → Type*} {r : ∀ δ, Plots (D δ)}

/-- A geometric chart of one topological type is a geometric chart
of the disjoint union, keeping the original coordinates. -/
def includeType (hr : ∀ δ, ParamStable (r δ)) {δ : Δ} (hl : Descent.Local (r δ))
    (C : GeometricChart (r δ)) : GeometricChart (sumPlots r) where
  D := C.D
  c t := ⟨δ,C.c t⟩
  inj := fun _ _ h => C.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  openD := C.openD
  open_iff W := by
    rw [sumPlots.open_iff hr,← C.open_iff]
    have e : Sigma.mk δ ⁻¹' ((fun t => (⟨δ,C.c t⟩ : Σ d, D d)) '' W) = C.c '' W := by
        ext y
        constructor
        · rintro ⟨t,ht,he⟩
          exact ⟨t,ht,eq_of_heq (Sigma.mk.inj_iff.mp he).2⟩
        · rintro ⟨t,ht,rfl⟩
          exact ⟨t,ht,rfl⟩
    constructor
    · intro h
      rw [← e]
      exact h δ
    intro h i
    by_cases hi : δ = i
    · subst i
      rwa [e]
    intro P q _
    convert isOpen_empty (X := P.Pts) using 1
    ext x
    exact iff_of_false (by rintro ⟨t,_,he⟩; exact hi (congrArg Sigma.fst he)) (notMem_empty _)
  read P a h := C.read P a ((sumPlots.mk_iff hr hl P _).mp h)
  descend := by
    intro P F _ _ _ u hu Q k hk a ha
    apply C.descend P F (fun t y => u t ⟨δ,y⟩) _ Q k hk a ha
    intro B l hl' y hy
    exact hu B l hl' _ (sumPlots.mk (hr _) hy)

end GeometricChart

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
