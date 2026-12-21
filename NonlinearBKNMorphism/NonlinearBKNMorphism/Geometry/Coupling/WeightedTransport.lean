import NonlinearBKNMorphism.Geometry.Coupling.RelativeVolume

/-!
# Differentiating a function integrated on a compact fiber

A closed two-form supplies the horizontal derivative. After multiplying
the relative partition of unity by the function, the local transport
identity includes all variations of the actual fiber measure.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor MeasureTheory Set Filter
open scoped Topology ContDiff Manifold

variable {A B V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

local notation "m" => (Module.finrank ℝ V / 2)
local notation "eV" => Module.finBasis ℝ V

open FiberTransport

variable {F : ∀ s, SymplecticSlice V Y f s W} {q : OpenPartialHomeomorph S B}

def RelativePatch.weighted (P : RelativePatch F q) {g : X → ℝ}
    (hg : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g) : RelativePatch F q :=
  { P with
    weight := P.weight * g
    regular := P.regular.mul hg
    support b hb y h := P.support b hb y (tsupport_mul_subset_left h) }

omit [FiniteDimensional ℝ V] in
theorem RelativeCover.weighted_sum (C : RelativeCover F q) {g : X → ℝ}
    (hg : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g) (x : X) (hx : f x ∈ q.source) :
    ∑ i, ((C.patch i).weighted hg).weight x = g x := by
  change ∑ i, (C.patch i).weight x * g x = _
  rw [← Finset.sum_mul,C.partition x hx,one_mul]

namespace RelativeCover
open RelativePatch FiberTransport.ClosedChart

variable [FiniteDimensional ℝ B] (C : RelativeCover F q) {b : B}
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)

variable {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g)

include hf hg

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem weighted_derivative (x : X) (hx : f x ∈ q.source) (v : TangentSpace 𝓘(ℝ,A) x) :
    ∑ i, D A ℝ ((C.patch i).weighted hg).weight x v = D A ℝ g x v := by
  let w (i : Fin C.count) := ((C.patch i).weighted hg).weight
  have d (i) : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ) (w i) x :=
    (((C.patch i).weighted hg).regular x).mdifferentiableAt (by simp)
  have h (t : Finset (Fin C.count)) :
      MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ) (∑ i ∈ t, w i) x ∧
      mvfderiv 𝓘(ℝ,A) (∑ i ∈ t, w i) x v =
        ∑ i ∈ t, mvfderiv 𝓘(ℝ,A) (w i) x v := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,mvfderiv_zero,zero_apply]
      exact ⟨mdifferentiableAt_const,trivial⟩
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,mvfderiv_add (d i) ih.1,add_apply,ih.2]
      exact ⟨(d i).add ih.1,rfl⟩
  have he : (∑ i, w i) =ᶠ[𝓝 x] g := by
    filter_upwards [(q.open_source.preimage hf.continuous).eventually_mem hx] with y hy
    rw [Finset.sum_apply]
    exact C.weighted_sum hg y hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ))
  exact (h Finset.univ).2.symm.trans (DFunLike.congr_fun hd v)

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

include C hs hc

omit hf in
theorem weighted_decompose (hb : b ∈ q.target) :
    (∫ y, g ((F (q.symm b)).incl y) ∂(F (q.symm b)).measure) =
      (((Module.finrank ℝ V / 2)).factorial : ℝ) * ∑ i, localMass ((C.patch i).weighted hg) b := by
  let G := F (q.symm b)
  have h (i) := ((C.patch i).weighted hg).weight_integral hs hc hb
  have ha (y : Y) : g (G.incl y) = ∑ i, ((C.patch i).weighted hg).weight (G.incl y) :=
    (C.weighted_sum hg _ (by rw [G.projects]; exact q.map_target hb)).symm
  change (∫ y, g (G.incl y) ∂G.measure) = _
  simp_rw [ha]
  rw [integral_finsetSum _ (fun i _ =>
    show Integrable (fun y => ((C.patch i).weighted hg).weight (G.incl y)) G.measure
      from (h i).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).2

/-- Differentiate the actual measure integral against any orthogonal lift. -/
theorem weighted_transport (hb : b ∈ q.target) (u : B)
    (R : Y → A) (hr : ∀ y, LiftCondition f W ((F (q.symm b)).incl y) (D B B q.symm b u) (R y)) :
    fderiv ℝ (fun t => ∫ y, g ((F (q.symm t)).incl y) ∂(F (q.symm t)).measure) b u =
      ∫ y, D A ℝ g ((F (q.symm b)).incl y) (R y) ∂(F (q.symm b)).measure := by
  let G := F (q.symm b)
  let r := (((Module.finrank ℝ V / 2)).factorial : ℝ)
  let M := fun i => (C.patch i).weighted hg
  let a (i : Fin C.count) := localMass (M i)
  have h (i) := ((M i).closed hs hc).transport (M i).compact (M i).inside
    (M i).cutoff_reg (M i).cutoff_zero (Module.finBasis ℝ V).addHaar hb
  have hd (i : Fin C.count) : DifferentiableAt ℝ (a i) b := (h i).1
  have he : (fun t => ∫ y, g ((F (q.symm t)).incl y) ∂(F (q.symm t)).measure) =ᶠ[𝓝 b]
      fun t => r * ∑ i, a i t :=
    (q.open_target.eventually_mem hb).mono fun _ ht => C.weighted_decompose hs hc hg ht
  have d := ((HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd i).hasFDerivAt)).const_mul r).congr_of_eventuallyEq he
  rw [d.fderiv,smul_apply,smul_eq_mul,sum_apply,Finset.mul_sum]
  have e (i) := (M i).weight_derivative C.forward C.backward hf hs hc hb u R hr
  let w (i : Fin C.count) (y : Y) := D A ℝ (M i).weight (G.incl y) (R y)
  have eq (i : Fin C.count) : r * fderiv ℝ (a i) b u = ∫ y, w i y ∂G.measure :=
    (congrArg (r * ·) ((h i).2 u)).trans (e i).2.symm
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => show Integrable (w i) G.measure from (e i).1)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    C.weighted_derivative hf hg _ (by rw [G.projects]; exact q.map_target hb) (R y))

/-- A normalized function has zero mean horizontal derivative. -/
theorem derivative_mean_zero (hq : s ∈ q.source) (v : B)
    (R : X → A) (hr : ∀ x, f x = s → LiftCondition f W x v (R x))
    (hz : ∀ᶠ t in 𝓝 s, (∫ y, g ((F t).incl y) ∂(F t).measure) = 0) :
    (∫ y, D A ℝ g ((F s).incl y) (R ((F s).incl y)) ∂(F s).measure) = 0 := by
  let t := q s
  let u := D B B q s v
  have ht : t ∈ q.target := q.map_source hq
  have he : q.symm t = s := q.left_inv hq
  have hu : D B B q.symm t u = v :=
    chartInverse_forward q C.forward C.backward s hq v
  have hl (y : Y) : LiftCondition f W ((F (q.symm t)).incl y) (D B B q.symm t u)
      (R ((F (q.symm t)).incl y)) := by
    rw [hu,he]
    exact hr _ ((F s).projects y)
  have e := C.weighted_transport hf hs hc hg ht u (fun y => R ((F (q.symm t)).incl y)) hl
  have eq : (fun t => ∫ y, g ((F (q.symm t)).incl y) ∂(F (q.symm t)).measure) =ᶠ[𝓝 t]
      fun _ => (0 : ℝ) := by
    rw [← he] at hz
    exact (q.continuousAt_symm ht).eventually hz
  rw [eq.fderiv_eq, fderiv_fun_const, he] at e
  exact e.symm

end RelativeCover
end NonlinearBKNMorphism.Coupling.Global


