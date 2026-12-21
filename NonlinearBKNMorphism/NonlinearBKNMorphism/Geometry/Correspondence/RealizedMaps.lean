import NonlinearBKNMorphism.Geometry.Correspondence.RealizedInverse

/-!
# Degree-zero arrows on the holomorphic realizations

The degree condition is the original exterior degree evaluated on
the underlying smooth morphism. The correspondence preserves the
pointwise total map and needs no compactness of either fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Bochner SmoothMorphism Coupling.Global
open scoped Manifold ContDiff

attribute [local instance] functorReal functorTower functorManifold functorConnected
  chartsModule chartsTower

set_option maxHeartbeats 1200000

variable {K : KahlerBase.{0}} {L M : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]
    {c : Reduction.{0,0} L} {d : Reduction.{0,0} M}
    (X : Realization c) (Y : Realization d)

attribute [local instance] comparisonMeasurable comparisonBorel comparisonSpace
  comparisonBorelSpace quotientMeasurable quotientBorel

variable (h : (x : Domain L) → Hermitian _ ((inducedJ (monodromyBundle L) c.H).J x))
    (reg : SourcePower.Regular c.H h) (hX : X.Smooth) (hY : Y.Smooth)

/-- The uncorrected wedge degree of the underlying smooth map vanishes. -/
def DegreeZero (F : HiggsMorphisms.Hom X.obj Y.obj) : Prop :=
  HiggsOfZeroWedgeDegree
    (Ω₁ := c.charts.coupling) (Ω₂ := d.charts.coupling)
    (g₁ := c.g) (g₂ := d.g) (θ := c.θ) (η := d.θ) (G := d.H)
    (X.underlying Y hX hY F) h c.charts.conjugate d.charts.conjugate reg

/-- The comparison on degree-zero arrows for arbitrary smooth realizations. -/
def holomorphicEquiv : c.HiggsMaps d h reg ≃
    {F : HiggsMorphisms.Hom X.obj Y.obj // X.DegreeZero Y h reg hX hY F} where
  toFun f := ⟨X.toHom Y f.val f.property.choose,by
    unfold DegreeZero
    rw [underlying_toHom]
    exact f.property⟩
  invFun F := ⟨X.underlying Y hX hY F.val,F.property⟩
  left_inv f := Subtype.ext (X.underlying_toHom Y hX hY f.val f.property.choose)
  right_inv F := Subtype.ext (X.toHom_underlying Y hX hY F.val)

theorem holomorphicEquiv_apply (f : c.HiggsMaps d h reg) (x : Domain L) :
    (X.holomorphicEquiv Y h reg hX hY f).val.map (X.e x) = Y.e (f.val.map x) :=
  X.toHom_apply Y f.val f.property.choose x

theorem holomorphicEquiv_symm_val
    (F : {F : HiggsMorphisms.Hom X.obj Y.obj // X.DegreeZero Y h reg hX hY F}) :
    ((X.holomorphicEquiv Y h reg hX hY).symm F).val = X.underlying Y hX hY F.val := rfl

theorem holomorphicEquiv_symm_apply
    (F : {F : HiggsMorphisms.Hom X.obj Y.obj // X.DegreeZero Y h reg hX hY F})
    (x : Domain L) :
    F.val.map (X.e x) = Y.e (((X.holomorphicEquiv Y h reg hX hY).symm F).val.map x) :=
  X.underlying_apply Y hX hY F.val x

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization
