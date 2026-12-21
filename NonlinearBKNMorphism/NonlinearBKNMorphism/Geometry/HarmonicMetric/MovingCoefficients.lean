import NonlinearBKNMorphism.Geometry.Linearization.HiggsFromCover
import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionUnitary

/-!
# The quotient lift and Higgs tensor in a moving frame

Start with an adapted complex chart and translate the section to zero
using a smooth family of fiber frames. The antiholomorphic coefficient
is the base Dolbeault derivative of the new fiber coordinate. The Higgs
coefficient is transported by the linear part of that coordinate.
Both identities hold throughout the overlap.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric.MovingChart

set_option maxHeartbeats 400000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

section Forward

variable (A : Adapted (B := B) (V := E) P.f P.J) (u : SmoothSection B E P.f)
    (F : Gauge (base A u).target E) {p : B × E}
    (hp : p ∈ A.total.target) (ht : p.1 ∈ (base A u).target)

local notation "σ" => ProductChart.localGraph u (product A)
local notation "M" => centered A u F

include hp ht in
theorem forward_source : A.total.symm p ∈ (M).total.source := by
  refine ⟨A.total.map_target hp,?_⟩
  change (A.total (A.total.symm p)).1 ∈ (base A u).target
  rwa [A.total.right_inv hp]

include hp in
private theorem forward_eq : (M).total (A.total.symm p) = F.forward σ p :=
  congrArg (F.forward σ) (A.total.right_inv hp)

include hp ht in
theorem forward_target : F.forward σ p ∈ (M).total.target := by
  rw [← forward_eq A u F hp]
  exact (M).total.map_source (forward_source A u F hp ht)

include hp ht in
theorem forward_inverse : (M).total.symm (F.forward σ p) = A.total.symm p := by
  rw [← forward_eq A u F hp]
  exact (M).total.left_inv (forward_source A u F hp ht)

include hp ht in
private theorem horizontal_of_zero (O : Centered.Operators P) (v : B)
    (hz : (product A).field O.A O.D false v p = 0) :
    (M).horizontal O false v (F.forward σ p) =
      HarmonicMetric.dbar (fun y => (F.forward σ y).2) v p := by
  let K := (product A).transition (M).product
  have he : K =ᶠ[𝓝 p] fun y => (F.forward σ y).2 := by
    filter_upwards [A.total.open_target.mem_nhds hp] with y hy
    exact congrArg Prod.snd (forward_eq A u F hy)
  have hc := ((product A).fiber_change (M).product (y := p) hp
    (forward_source A u F hp ht)).1
  have e : (M).horizontal O false v (F.forward σ p) =
      basePart K false v p.1 p.2 + verticalD K p ((product A).field O.A O.D false v p) := by
    change readCoord (fiberComponentD B E (M).product.g ((M).total.symm (F.forward σ p)))
      (representative P O.A O.D false _ (Linearization.baseD A.base.symm p.1 v)) = _
    rw [forward_inverse A u F hp ht]
    exact hc.read _ false v (representative_projection O.A O.D false _)
  rw [e,hz,map_zero,add_zero]
  change HarmonicMetric.dbar K v p = _
  simp only [HarmonicMetric.dbar,Pi.smul_apply,Pi.add_apply,HarmonicMetric.base,
    he.fderiv_eq (𝕜 := ℝ)]

include hp ht in
private theorem transported_theta (O : Centered.Operators P) (v : B) :
    ((M).data O).T v (F.forward σ p) =
      F.map p.1 (readCoord (fiberComponentD B E (product A).g (A.total.symm p))
        (O.θ.field _ (Linearization.baseD A.base.symm p.1 v)).val) := by
  have hy := forward_target A u F hp ht
  rw [(M).theta_eq O hy,(M).direction_eq hy,forward_inverse A u F hp ht]
  have hf := frame A u F (forward_source A u F hp ht)
    (O.θ.field _ (Linearization.baseD A.base.symm p.1 v))
  rw [A.total.right_inv hp] at hf
  exact hf

end Forward

variable (O : Centered.Operators P)
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P O.D)) (hC : C.toCover.Smooth)
    (i : X) (u : SmoothSection B E P.f)

variable (F : Gauge (base (C.adapted hC i) u).target E) {p : B × E}
    (hp : p ∈ (C.adapted hC i).total.target) (ht : p.1 ∈ (base (C.adapted hC i) u).target)

include hp ht in
/-- In the original holomorphic chart the quotient coefficient vanishes.
After recentering it is the base (0,1) derivative of the moving coordinate. -/
theorem horizontal_eq (v : B) :
    (centered (C.adapted hC i) u F).horizontal O false v
      (F.forward ((product (C.adapted hC i)).localGraph u) p) =
      HarmonicMetric.dbar (fun y => (F.forward ((product (C.adapted hC i)).localGraph u) y).2) v p := by
  have hy : p ∈ (C.atPoint i).e.target := hp
  have h₀ := C.canonical hC i (y := p) hy v
  have hz : (product (C.adapted hC i)).field O.A O.D false v p = 0 := by
    rw [ProductChart.field,coefficient_false]
    exact h₀
  exact horizontal_of_zero (P := P) (C.adapted hC i) u F (p := p) hp ht O v hz

include hp ht in
/-- In the centered chart the given Higgs tensor is transported by the
fiber derivative of the moving coordinate. -/
theorem higgs_eq (v : B) :
    ((centered (C.adapted hC i) u F).data O).T v
      (F.forward ((product (C.adapted hC i)).localGraph u) p) =
      F.map p.1 (C.higgsCoeff hC i O.θ p v) := by
  have hy : p ∈ (C.atPoint i).e.target := hp
  have he := C.expression hC i (y := p) (θ := O.θ) hy v
  refine Eq.trans (transported_theta (P := P) (C.adapted hC i) u F (p := p) hp ht O v) ?_
  exact congrArg (F.map p.1) he.symm

end NonlinearBKNMorphism.HarmonicMetric.MovingChart
