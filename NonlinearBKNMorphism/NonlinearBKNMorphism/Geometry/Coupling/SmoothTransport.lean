import NonlinearBKNMorphism.Geometry.Coupling.WeightedTransport
import NonlinearBKNMorphism.Geometry.Coupling.LocalTransport
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smoothness of fiber integrals in relative charts

The compact set controlling a relative cutoff is independent of the
base point. This allows parametric integration on each box without
requiring any smooth dependence of the chosen fiber parametrizations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MeasureTheory Set Filter FiberTransport
open scoped Topology ContDiff Manifold

private theorem smooth_product {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) {g : ι → E → ℝ} {x : E} (h : ∀ i, ContDiffAt ℝ ∞ (g i) x) :
    ContDiffAt ℝ ∞ (fun t => ∏ i ∈ J, g i t) x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

variable {A B V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

variable {F : ∀ s, SymplecticSlice V Y f s W} {q : OpenPartialHomeomorph S B}
    [FiniteDimensional ℝ B]

private theorem density_smooth (P : RelativePatch F q)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)
    (t : B × V) (ht : t ∈ q.target ×ˢ P.O) :
    ContDiffAt ℝ ∞ (density (Module.finBasis ℝ V) P.form) t := by
  let e := Module.finBasis ℝ V
  have ho := q.open_target.prod P.fiber
  have h : ContDiffAt ℝ ∞ P.form t :=
    (regularity_plot hs ho P.smooth).1.contDiffAt (ho.mem_nhds ht)
  unfold density
  refine ContDiffAt.sqrt ?_ ((P.closed hs hc).positive t ht).ne'
  simp_rw [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (smooth_product _ ?_)
  intro j
  exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ ![(0,e (σ j)),(0,e j)]).contDiff.contDiffAt.comp
    t h

variable [MeasurableSpace V] [BorelSpace V]

namespace RelativeCover

/-- The mass of a single weighted patch is smooth in the base coordinates. -/
theorem localMass_smooth (P : RelativePatch F q)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W) :
    ContDiffOn ℝ ∞ (localMass P) q.target := by
  let ν := (Module.finBasis ℝ V).addHaar
  let integrand := fun b z => (P.cutoff * density (Module.finBasis ℝ V) P.form) (b,z)
  have ho := q.open_target.prod P.fiber
  have hreg : ContDiffOn ℝ ∞ integrand.uncurry (q.target ×ˢ P.K) := by
    intro t ht
    have h : t ∈ q.target ×ˢ P.O := ⟨ht.1, P.inside ht.2⟩
    have hp := (P.regular _).comp t (P.smooth.contMDiffAt (ho.mem_nhds h))
    have hχ : ContDiffAt ℝ ∞ P.cutoff t :=
      (contMDiffAt_iff_contDiffAt.mp hp).congr_of_eventuallyEq
        ((ho.eventually_mem h).mono fun _ hy => indicator_of_mem hy _)
    exact (hχ.mul (density_smooth P hs hc t h)).contDiffWithinAt
  have hI : ContDiffOn ℝ ∞ (fun b => ∫ z in P.K, integrand b z ∂ν) q.target :=
    hreg.parametric_integral q.open_target P.compact Subset.rfl P.compact.measure_lt_top.ne
  apply hI.congr
  intro b hb
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by simp only [integrand, Pi.mul_apply, P.cutoff_zero b hb z hz, zero_mul])

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- Integrating a smooth test function gives a smooth function in each
base chart of the relative cover. -/
theorem weighted_smooth (C : RelativeCover F q)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g) :
    ContDiffOn ℝ ∞ (fun b => ∫ y, g ((F (q.symm b)).incl y) ∂(F (q.symm b)).measure)
      q.target := by
  have h : ContDiffOn ℝ ∞ (fun b =>
      (((Module.finrank ℝ V / 2)).factorial : ℝ) * ∑ i, localMass ((C.patch i).weighted hg) b)
      q.target :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ =>
      localMass_smooth ((C.patch i).weighted hg) hs hc)
  exact h.congr fun _ hb => C.weighted_decompose hs hc hg hb

end RelativeCover

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [T2Space S] [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Smoothness of the geometric fiber integral for test functions defined
on a neighborhood of a fiber. -/
theorem smooth_fiber_integral
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)
    (cov : HasRelativeCovers (B := B) F)
    {g : X → ℝ} {U : Set S} (ho : IsOpen U) (ht : s ∈ U)
    (hg : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g (f ⁻¹' U)) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (fun t => ∫ y, g ((F t).incl y) ∂(F t).measure) s := by
  obtain ⟨q,hq,⟨C⟩⟩ := cov s
  obtain ⟨h,hh,he⟩ := extend_near_fiber hf hg ho ht
  let M (a : X → ℝ) (t : S) := ∫ y, a ((F t).incl y) ∂(F t).measure
  have hm : ContDiffAt ℝ ∞ (M h ∘ q.symm) (q s) :=
    (C.weighted_smooth hs hc hh).contDiffAt (q.open_target.mem_nhds (q.map_source hq))
  have hq' := C.forward.contMDiffAt (q.open_source.mem_nhds hq)
  have hi : M g =ᶠ[𝓝 s] (M h ∘ q.symm) ∘ q := by
    filter_upwards [he, q.open_source.eventually_mem hq] with t he' ht'
    change M g t = M h (q.symm (q t))
    rw [q.left_inv ht']
    exact integral_congr_ae (Eventually.of_forall fun y => he' _ ((F t).projects y))
  exact ((contMDiffAt_iff_contDiffAt.mpr hm).comp s hq').congr_of_eventuallyEq hi

end NonlinearBKNMorphism.Coupling.Global

