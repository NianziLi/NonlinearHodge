import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsVariation
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

/-- Evaluate the field of u using the fixed lift σ, even when σ is
holomorphic only for a different complex structure. -/
def evalAt (A : Atlas P E S G ι) (σ : ℂ → P) (i : ι) (z : ℂ)
    (u : FixedTensor ι E Z) : Z :=
  u.Φ i (A.c i (σ z)) (fderiv ℝ (A.c i ∘ σ) z 1)

omit [Group G] [TopologicalSpace G] in
theorem FrameGerm.eval_self (hs : FrameGerm A d u σ z a) (hi : σ z ∈ (A.c i).source) :
    evalAt A σ i z u = a :=
  (((hs.1.2.2.2 i hi).2 1).2).trans (one_smul ℂ a)

theorem FrameGerm.fixed_eval (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hu : fixedPair A H e F u)
    (hs : FrameGerm A d v σ z a) (hi : σ z ∈ (A.c i).source) (ht : FrameGerm A d u τ z b)
    {g : G} (he : A.R g (σ z) = τ z) :
    b = adjointAt H e g⁻¹ (evalAt A σ i z u) := by
  let j := A.tr i g
  let ρ := A.R g ∘ σ
  obtain ⟨hj,hx⟩ := translated_point hi g
  have hj' : τ z ∈ (A.c j).source := he ▸ hj
  obtain ⟨ds,_⟩ := hs.1.2.2.2 i hi
  obtain ⟨dt,et⟩ := ht.1.2.2.2 j hj'
  have htρ : A.c j ∘ ρ =ᶠ[𝓝 z] A.c i ∘ σ := by
    filter_upwards [hs.1.2.2.1.eventually ((A.c i).open_source.mem_nhds hi)] with y hy
    exact (translated_point hy g).2
  have dρ : DifferentiableAt ℝ (A.c j ∘ ρ) z := ds.congr_of_eventuallyEq htρ
  have cρ : ContinuousAt ρ z := (A.cR g).continuousAt.comp hs.1.2.2.1
  have hp : A.π ∘ τ =ᶠ[𝓝 z] A.π ∘ ρ := by
    filter_upwards [ht.2,hs.2] with y hτ hσ
    exact (hτ.trans hσ.symm).trans ((A.fibers (σ y) (ρ y)).mpr ⟨g,rfl⟩)
  obtain ⟨w,hw⟩ := lift_difference_vertical pr hc (show τ z = ρ z from he.symm) hj'
    ht.1.2.2.1 cρ dt dρ hp 1
  have hjt := (A.c j).map_source hj'
  have hzero : u.Φ j (A.c j (τ z)) (infinitesimal A H e j (τ z) w) = 0 := by
    have hz := (hu.2.2 0 (Set.mem_univ _) j _ hjt).1 w
    rw [(A.c j).left_inv hj'] at hz
    exact hz
  rw [← hw,map_sub] at hzero
  have hφ := sub_eq_zero.mp hzero
  have hx' : A.c j (τ z) = A.c i (σ z) := he ▸ hx
  have h1 : u.Φ j (A.c j (τ z)) (fderiv ℝ (A.c j ∘ τ) z 1) = b :=
    (et 1).2.trans (one_smul ℂ b)
  rw [h1,htρ.fderiv_eq,hx'] at hφ
  exact hφ.trans ((hu.2.2 0 (Set.mem_univ _) i _ ((A.c i).map_source hi)).2 g _)

variable [IsTopologicalGroup G]

theorem actual_frame (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) (r : Subtype (stablePair A j.e H e F))
    (hr : Quot.mk _ r = w.val) (hz : z ∈ (j.e k).target) :
    ∃ τ b, FrameGerm A (j.e k) r.val τ z b := by
  obtain ⟨u,hu⟩ := fiber_has_square pr hc hz w
  rw [← hr] at hu
  have hm : u ∈ classValues hc k z (Quot.mk _ r : stableClasses A j.e H e F) := by
    rw [hu]
    rfl
  change u ∈ squareValues hc A (j.e k) z r.val at hm
  obtain ⟨τ,b,ht,_⟩ := hm
  exact ⟨τ,b,ht⟩

variable [FiniteDimensional ℂ Z]

theorem fixed_lift_square (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) (r : Subtype (stablePair A j.e H e F))
    (hr : Quot.mk _ r = w.val)
    (hs : FrameGerm A (j.e k) v σ z a) (hi : σ z ∈ (A.c i).source) :
    (fiberQuadratic (j := j) pr hc w).val k z =
      hc.chartKilling (evalAt A σ i z r.val) (evalAt A σ i z r.val) := by
  obtain ⟨τ,b,ht⟩ := actual_frame (j := j) pr hc w r hr hs.1.1
  obtain ⟨g,hg⟩ := (A.fibers _ _).mp (hs.1.2.1.trans ht.1.2.1.symm)
  rw [fiberQuadratic_frame (j := j) pr hc w r hr ht,
    hs.fixed_eval pr hc r.property.1 hi ht hg,hc.adjoint_killing]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
