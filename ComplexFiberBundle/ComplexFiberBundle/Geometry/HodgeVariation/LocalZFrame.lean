import ComplexFiberBundle.Geometry.HodgeVariation.IntegralFrameTopology

/-! Finite integral frames of the first higher direct image on curves.
The only connectivity hypothesis is on the chosen central curve. -/
noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open FlatPeriods.CechPeriod FlatPeriods
open scoped ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X C : Type} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace C] {f : X → S} {s : S}

namespace IntegralFrame
variable (p : Products f) (b : FamilyChart f s C)

def periods (t : S) (ht : t ∈ b.U) : lattice p t →+ FlatPeriods.Lattice C where
  toFun n := (evaluateStalk p t n).comp (homology (FlatPeriods.cm (homeo b t ht)))
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    simp
  map_add' n m := by
    apply AddMonoidHom.ext
    intro z
    simp

theorem periods_eq (t : S) (ht : t ∈ b.U) (n : lattice p t) :
    periods p b t ht n = evaluate C ℤ (coord p b t ht n) := by
  let g := FlatPeriods.cm (homeo b t ht)
  change (evaluate _ ℤ (traceZ p t n)).comp (homology g) =
    evaluate _ ℤ (restrictClass g (traceZ p t n))
  generalize traceZ p t n = a
  refine Quot.inductionOn a ?_
  intro u
  exact (AddMonoidHom.ext (cycles_pull u g (restrictRep g u) (fun _ _ => rfl))).symm

variable [ConnectedSpace C] (hl : HasLocalContractions C)
include hl in
theorem periods_bijective (t : S) (ht : t ∈ b.U) :
    Function.Bijective (periods p b t ht) := by
  have he : ⇑(periods p b t ht) = evaluate C ℤ ∘ coord p b t ht :=
    funext (periods_eq p b t ht)
  rw [he]
  exact (evaluate_bijective hl).comp ⟨coord_injective p b t ht,coord_surjective p b t ht⟩

def frame (t : S) (ht : t ∈ b.U) : lattice p t ≃ₗ[ℤ] FlatPeriods.Lattice C :=
  (AddEquiv.ofBijective _ (periods_bijective p b hl t ht)).toIntLinearEquiv

theorem frame_apply (t : S) (ht : t ∈ b.U) (n : lattice p t) :
    frame p b hl t ht n = evaluate C ℤ (coord p b t ht n) := periods_eq p b t ht n

theorem frame_regular (t : S) (ht : t ∈ b.U) (x : ∀ y, lattice p y) :
    ZReg p t x ↔ ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ b.U,
      frame p b hl y hy (x y) = frame p b hl t ht (x t) := by
  rw [regular_iff p b t ht x]
  simp only [frame_apply,(evaluate_bijective (A := ℤ) hl).injective.eq_iff]

end IntegralFrame

theorem localZFrame (family : SmoothProjectiveCurves f) (s : S)
    [ConnectedSpace (CurveFiber f s)] :
    ∃ (W : Opens S) (n : ℕ)
      (z : ∀ t : S, t ∈ W → lattice (productsOfCurve family) t ≃ₗ[ℤ] (Fin n → ℤ)),
      s ∈ W ∧ ∀ t (ht : t ∈ W) x, ZReg (productsOfCurve family) t x ↔
        ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ W, z y hy (x y) = z t ht (x t) := by
  let P := family.localChart s
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff P
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact P
  obtain ⟨c,H⟩ := FiberChart.manifold P (family.compatible s s)
  let _ := c
  let _ : IsManifold 𝓘(ℂ, ℂ) ∞ (CurveFiber f s) := H
  obtain ⟨r,⟨e⟩⟩ := curveIntegralHomologyFiniteFree (CurveFiber f s)
  let m : FlatPeriods.Mark (CurveFiber f s) := ⟨r,e⟩
  let L : FlatPeriods.Lattice (CurveFiber f s) ≃ₗ[ℤ] (Fin r → ℤ) :=
    (FlatPeriods.integerCoordinates m).toIntLinearEquiv
  let p := productsOfCurve family
  let b : FamilyChart f s (CurveFiber f s) := p.chart s
  let hl := (FlatPeriods.fiberGeometry family s).1
  refine ⟨IntegralFrame.dom b,r,fun t ht =>
    (IntegralFrame.frame p b hl t ht).trans L,b.center,?_⟩
  intro t ht x
  rw [IntegralFrame.frame_regular p b hl t ht x]
  simp only [LinearEquiv.trans_apply,L.injective.eq_iff]
  rfl

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
