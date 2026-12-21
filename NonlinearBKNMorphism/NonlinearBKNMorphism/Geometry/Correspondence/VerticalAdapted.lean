import NonlinearBKNMorphism.Geometry.Correspondence.VerticalModel
import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity

/-!
# An adapted chart from a change of fiber coordinates

Composing a real product patch with a smooth map intertwining its
vertical complex structure with multiplication by I keeps the given
base chart and gives the fiberwise Cauchy–Riemann identity.
-/

noncomputable section

open Filter Set TopologicalSpace
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs.ComplexCoordinates

namespace ComplexFiberBundle.Geometry.ComplexBundles.ProductPatch

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} (p : ProductPatch P)

local notation "I₀" => 𝓘(ℝ,B × V)

/-- Lift a local solution of the model coordinate problem back to the
original bundle, without changing the preferred base coordinates. -/
theorem adapted_of_model {y : X} (hy : y ∈ p.c.source)
    (e : OpenPartialHomeomorph (B × V) (B × V))
    (he : p.c y ∈ e.source) (hu : e.source ⊆ p.c.target)
    (hd : ∀ x ∈ e.source, (e x).1 = x.1 ∧ ContDiffAt ℝ ∞ e x ∧
      ContDiffAt ℝ ∞ e.symm (e x) ∧ ∀ w : V,
        fderiv ℝ e x (0,p.modelJ x w) = (0,Complex.I • (fderiv ℝ e x (0,w)).2)) :
    ∃ c : Adapted (B := B) (V := V) P.f P.J,
      y ∈ c.total.source ∧ c.base = chartAt B p.s := by
  let _ := complexBaseSmooth B S
  let c := p.c.trans e
  have f (z : X) (hz : z ∈ c.source) : ContMDiffAt I₀ I₀ ∞ c z := by
    have dp := p.forward.contMDiffAt (p.c.open_source.mem_nhds hz.1)
    have de := contMDiffAt_iff_contDiffAt.mpr (hd (p.c z) hz.2).2.1
    exact de.comp z dp
  have g (z : B × V) (hz : z ∈ c.target) : ContMDiffAt I₀ I₀ ∞ c.symm z := by
    have h := e.map_target hz.1
    have dp := p.backward.contMDiffAt (p.c.open_target.mem_nhds (hu h))
    have de := (hd _ h).2.2.1
    rw [e.right_inv hz.1] at de
    exact dp.comp z (contMDiffAt_iff_contDiffAt.mpr de)
  refine ⟨{ total := c
            base := chartAt B p.s
            total_smooth := fun z hz => (f z hz).contMDiffWithinAt
            total_inverse := fun z hz => (g z hz).contMDiffWithinAt
            base_holomorphic := contMDiffOn_chart
            base_inverse := contMDiffOn_chart_symm
            base_regular := fun _ ht => base_regular ht
            lies_over := fun z hz => p.lies z hz.1
            projection := fun z hz => (hd (p.c z) hz.2).1.trans (p.over z hz.1)
            fiber_holomorphic := ?_ }, ⟨hy,he⟩, rfl⟩
  intro z hz k
  obtain ⟨w,rfl⟩ := (p.vertLift_bijective hz.1).surjective k
  have dp := (p.forward.contMDiffAt (p.c.open_source.mem_nhds hz.1)).mdifferentiableAt
    (by simp)
  have de := (hd (p.c z) hz.2).2.1.differentiableAt (by simp)
  have ds : MDifferentiableAt I₀ 𝓘(ℝ,V) Prod.snd (c z) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have comp (v : RealT B V z) : fiberD c z v =
      (fderiv ℝ e (p.c z) (mfderiv I₀ I₀ p.c z v)).2 := by
    change mfderiv I₀ 𝓘(ℝ,V) (Prod.snd ∘ c) z v = _
    rw [mfderiv_comp _ ds ((f z hz).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,hasFDerivAt_snd.fderiv]
    change (mfderiv I₀ I₀ (e ∘ p.c) z v).2 = _
    erw [mfderiv_comp _ de.mdifferentiableAt dp,mfderiv_eq_fderiv]
    rfl
  rw [comp,comp,p.vertLift_coord hz.1,p.modelJ_apply hz.1,(hd (p.c z) hz.2).2.2.2]

end ComplexFiberBundle.Geometry.ComplexBundles.ProductPatch
