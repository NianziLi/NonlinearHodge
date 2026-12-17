import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.OpenHiggsRestriction

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified

variable {X Y : Type*} {r : Plots X} {i : Y → X}

/-- An open restriction of the coarse plots gives an ambient geometric
chart, with exactly the same coordinates and the same parameter domain. -/
def ambient_chart (hr : ParamStable r) (hi : Function.Injective i)
    (ho : PlotOpen r (range i)) (C : GeometricChart (inducedPlots (Saturated r) i)) :
    GeometricChart r where
  D := C.D
  c := i ∘ C.c
  openD := C.openD
  inj := hi.comp C.inj
  open_iff W := by
    rw [← C.open_iff W,image_comp]
    constructor
    · intro h T v hv
      have he : (i ∘ v) ⁻¹' (i '' (C.c '' W)) = v ⁻¹' (C.c '' W) := by
        rw [preimage_comp,preimage_image_eq _ hi]
      rw [← he]
      exact saturated_preimage_open h hv
    · intro h
      let e := Equiv.ofInjective i hi
      have ht : PlotOpen (inducedPlots r Subtype.val) (e.symm ⁻¹' (C.c '' W)) := by
        intro T v hv
        apply h T (e.symm ∘ v)
        have eq : i ∘ (e.symm ∘ v) = fun t => (v t).val :=
          funext fun t => congrArg Subtype.val (e.apply_symm_apply (v t))
        exact (show Saturated r T (i ∘ (e.symm ∘ v)) from
          eq.symm ▸ Descent.family_map hr T (fun t => (v t).val) hv)
      have he : i '' (C.c '' W) = Subtype.val '' (e.symm ⁻¹' (C.c '' W)) := by
        ext z
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨e y,by simpa using hy,rfl⟩
        · rintro ⟨y,hy,rfl⟩
          exact ⟨e.symm y,hy,congrArg Subtype.val (e.apply_symm_apply y)⟩
      rw [he]
      exact Marked.OpenRestriction.open_image hr ho ht
  read Q a h := C.read Q a (Descent.family_map hr Q _ h)
  descend P F _ _ _ u hu Q k hk a ha := by
    have h := (saturate_subplots r i).mp ((C.agrees (stable_subplots _ _ ) Q a).mp ha)
    exact h Q id (ParamHol.ident Q) F (fun z t => u (k z) t)
      (fun R b hb v hv => hu R (k ∘ b) (by have h₁ := ParamHol.comp hk hb; exact h₁) v hv)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
