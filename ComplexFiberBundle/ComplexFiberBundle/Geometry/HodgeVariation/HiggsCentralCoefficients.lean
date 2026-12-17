import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameRegularity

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

variable [FiniteDimensional ℂ Z]

namespace FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)
  (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u)

open BundleTypes ComplexSemisimple
variable {δ : Type*} {l : CurveAtlas S δ} {ρ : κ → δ} {n : ℕ}
    (R : Refines l j ρ) (w : Fiber F A l.e H e)
    (r : Subtype (stablePair A l.e H e F)) (hr : Quot.mk _ r = w.val)

def coeff (v : FixedTensor ι E Z) (k : κ) (z : ℂ) : Z :=
  if z ∈ (j.e k).target then evalAt A (U.σ k) (A.cover (U.σ k z)).choose z v else 0

omit [Group G] [FiniteDimensional ℂ Z] in
theorem coeff_center : U.coeff u = U.table := by
  funext i z
  unfold coeff table
  split
  · next hz => exact (U.frame i z hz).eval_self (A.cover (U.σ i z)).choose_spec
  · rfl

variable [IsTopologicalGroup G]
include pr hc in
omit [FiniteDimensional ℂ Z] in
theorem coeff_shift (hv : fixedPair A H e F v)
    (ht : FrameGerm A (j.e k) v τ z b) {g : G}
    (he : A.R g (U.σ k z) = τ z) :
    U.coeff v k z = adjointAt H e g b := by
  rw [coeff,ite_eq_left ht.1.1,(U.frame k z ht.1.1).fixed_eval pr hc hv
    (A.cover (U.σ k z)).choose_spec ht he]
  symm
  simpa only [inv_inv] using hc.adjoint_inverse g⁻¹
    (evalAt A (U.σ k) (A.cover (U.σ k z)).choose z v)


include R w hr pr hc
omit [FiniteDimensional ℂ Z] in
theorem frame_shift (hz : z ∈ (j.e k).target) :
    ∃ τ b g, FrameGerm A (j.e k) r.val τ z b ∧ A.R g (U.σ k z) = τ z := by
  obtain ⟨τ,b,⟨⟨_,hp,ht,hf⟩,he⟩⟩ := actual_frame (j := l) pr hc w r hr (R.target k hz)
  rw [← R.inv k] at hp he
  obtain ⟨g,hg⟩ := (A.fibers _ _).mp ((U.frame k z hz).1.2.1.trans hp.symm)
  exact ⟨τ,b,g,⟨⟨hz,hp,ht,hf⟩,he⟩,hg⟩

omit [FiniteDimensional ℂ Z] in
theorem coeff_eval (hz : z ∈ (j.e k).target) (hi : U.σ k z ∈ (A.c i).source) :
    U.coeff r.val k z = evalAt A (U.σ k) i z r.val := by
  obtain ⟨τ,b,g,ht,he⟩ := U.frame_shift pr hc R w r hr hz
  rw [U.coeff_shift pr hc r.property.1 ht he,
    (U.frame k z hz).fixed_eval pr hc r.property.1 hi ht he]
  simpa only [inv_inv] using hc.adjoint_inverse g⁻¹ (evalAt A (U.σ k) i z r.val)

include hu in
theorem coeff_smooth (hz : z ∈ (j.e k).target) (f : Z →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun y => f (U.coeff r.val k y)) z := by
  obtain ⟨i,hi⟩ := A.cover (U.σ k z)
  have hx : ContDiffAt ℝ ∞ (U.coeff r.val k) z := by
    apply (U.eval_smooth pr hc hu r.property.1 hz hi).congr_of_eventuallyEq
    filter_upwards [(j.e k).open_target.mem_nhds hz,
      (U.frame k z hz).1.2.2.1.eventually ((A.c i).open_source.mem_nhds hi)] with y hy hi'
    exact U.coeff_eval pr hc R w r hr hy hi'
  exact (f.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp z hx

omit [FiniteDimensional ℂ Z] in
theorem coeff_glue (i k : κ) (x : S) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    U.coeff r.val i (j.e i x) = (j.jac i k x) •
      adjointAt H e (U.ratio pr i (U.sectionAt k x)) (U.coeff r.val k (j.e k x)) := by
  let g := U.ratio pr i (U.sectionAt k x)
  obtain ⟨τ,b,q,ht,hq⟩ := U.frame_shift pr hc R w r hr ((j.e k).map_source hk)
  have he : A.R (g*q) (U.σ i (j.e i x)) =
      (τ ∘ j.e k ∘ (j.e i).symm) (j.e i x) := by
    have hk' := U.projects k x hk
    have hp : A.π (U.sectionAt k x) ∈ (j.e i).source := by rw [hk']; exact hi
    have hg := U.recover pr i (U.sectionAt k x) hp
    rw [hk'] at hg
    rw [Function.comp_apply,Function.comp_apply,(j.e i).left_inv hi,← pr.act]
    exact (congrArg (A.R q) hg).trans hq
  rw [U.coeff_shift pr hc r.property.1 (ht.reparam (j := j) hi hk) he,
    U.coeff_shift pr hc r.property.1 ht hq,hc.adjoint_product, map_smul]
  rfl

def asSection (hu : fixedPair A H e F u) (R : Refines l j ρ) (w : Fiber F A l.e H e)
    (r : Subtype (stablePair A l.e H e F)) (hr : Quot.mk _ r = w.val)
    (B : Module.Basis (Fin n) ℂ Z) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    forms (U.asPrincipal pr hc B).adjoint id := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨U.coeff r.val,fun i z hz => by simp [coeff,hz],?_⟩
  refine ⟨fun _ _ hz f => U.coeff_smooth pr hc hu R w r hr hz f,?_⟩
  intro i k x hi hk
  change U.coeff r.val i (j.e i x) = (j.jac i k x) •
    (hc.groupFrame B).Ad (U.ratio pr i (U.sectionAt k x)) (U.coeff r.val k (j.e k x))
  rw [hc.groupFrame_adj]
  exact U.coeff_glue pr hc R w r hr i k x hi hk
end FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
