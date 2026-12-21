import NonlinearBKNMorphism.Geometry.Correspondence.MixedVolumeDerivative
import NonlinearBKNMorphism.Geometry.Correspondence.ProperFiberAtlas

/-!
# Horizontal derivative of the integral of a function on a compact fiber

The derivative is taken after integration using a finite partition
over a base chart. The horizontal vector need only be chosen at the
points of the central fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open Set MeasureTheory Filter Coupling.Global MetricTensor Graphs
open scoped Manifold ContDiff Topology

variable {B V X S Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℂ,V) 1 Y] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V]
    [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [T2Space X] [CompactSpace Y] [Nonempty Y]
    {μ : Measure X} {τ : Measure B} {f : X → S}
    {q : OpenPartialHomeomorph S B} {s : S}
    {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2 * Module.finrank ℂ V)) ℝ V}
    {P : SubmersionAtlas μ τ e.addHaar f q}
    (F : FiberSlice V Y f s O)
    {r : X → ℝ}

local instance weightRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local notation "k₀" => Module.finrank ℂ V

set_option maxHeartbeats 900000

variable (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hq : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target)
    (hs : s ∈ q.source) (ho : P.Orients e O)

def weightForm (O : Subfibrations.TwoForm (B × V) X) (r : X → ℝ) (x : X) :=
  r x • powerField O k₀ x

def RegularWeight (P : SubmersionAtlas μ τ e.addHaar f q) (r : X → ℝ) : Prop :=
  ∀ i x, x ∈ (P.patch i).chart.source → ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ r x

omit [ChartedSpace B S] [T2Space X] in
theorem weight_plot (i : Fin P.count) :
    P.inProduct (weightForm O r) i =
      fun t => r ((P.patch i).chart.symm t) • powerPlot O k₀ (P.patch i).chart.symm t := by
  rw [← powerField_inProduct P O k₀ i]
  funext t
  exact ContinuousAlternatingMap.ext fun _ => rfl

variable (hr : P.RegularWeight r)

omit [ChartedSpace B S] [T2Space X] in
include ho hr in
theorem regular_weightForm : P.RegularForm (weightForm O r) := by
  intro i t ht
  rw [weight_plot]
  have h := (P.inverse i).contMDiffAt ((P.patch i).chart.open_target.mem_nhds ht)
  have ht' := (hr i _ ((P.patch i).chart.map_target ht)).comp t h
  exact ht'.contDiffAt.smul ((contDiffOn_powerPlot ho.1 k₀ (P.patch i).chart.open_target
    (P.inverse i)).contDiffAt ((P.patch i).chart.open_target.mem_nhds ht))

include hf hs ho hr

theorem weight_integral :
    Integrable (r ∘ F.incl) F.measure ∧
    P.chartPush (l := 0) e O (weightForm O r) (q s) (fun i => i.elim0) =
      ∫ y, r (F.incl y) ∂F.measure := by
  have reg := regular_weightForm ho hr
  rw [ho.chartPush_apply (l := 0) _ reg (q.map_source hs)]
  refine fiberIntegral_slice F hf hs (ho.form_regular _ reg) (r ∘ F.incl) ?_
  intro i y hy
  unfold formCoeff
  simp only [weight_plot,(P.patch i).chart.left_inv hy]
  change P.orientation e O i _ * (r (F.incl y) * P.verticalCoeff e O i _) =
    P.orientation e O i _ * P.verticalCoeff e O i _ * r (F.incl y)
  ring

include hq

variable (hfq : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q q.source)
    (hc : MixedClosed (B × V) B f O)
    (H : Y → (B × V)) (b : B)
    (hor : ∀ y v, D (B × V) B f (F.incl y) v = 0 → val O (F.incl y) ![H y,v] = 0)
    (hproj : ∀ y, D (B × V) B f (F.incl y) (H y) = D B B q.symm (q s) b)

include hfq hc hor hproj in
theorem weight_derivative :
    Integrable (fun y => D (B × V) ℝ r (F.incl y) (H y)) F.measure ∧
    extDeriv (P.chartPush (l := 0) e O (weightForm O r)) (q s) ![b] =
      ∫ y, D (B × V) ℝ r (F.incl y) (H y) ∂F.measure := by
  have reg := regular_weightForm ho hr
  rw [ho.chartPush_extDeriv (l := 0) hf reg (q.map_source hs)]
  let I := fun i t => P.orientation e O i t *
    relativeEval e ![b] (extDeriv (P.inProduct (weightForm O r) i) t)
  have hreg : P.RegularCoeff I := by
    intro i t ht hy
    apply (ho.regular i t ht hy).mul
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × V) ℝ (n := 2*k₀)
    have hd := L.contDiff.contDiffAt.comp t ((reg i t ht).fderiv_right (m := ∞) (by simp))
    exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ
      (slots (fun j => (0,e j)) (fun i => (![b] i,0)))).contDiff.contDiffAt.comp t hd
  refine fiberIntegral_slice F hf hs hreg (fun y => D (B × V) ℝ r (F.incl y) (H y)) ?_
  intro i y hy
  let u := F.incl y
  let c := (P.patch i).chart
  let t := c u
  let a := D (B × V) (B × V) c u (H y)
  let K := D (B × V) (B × V) c.symm t
  let p := r ∘ c.symm
  have ht : t ∈ c.target := c.map_source hy
  have ht' : t.1 = q s := (P.projects i _ hy).trans (congrArg q (F.projects y))
  have hx : c.symm t = u := c.left_inv hy
  have hinv := (P.inverse i).contMDiffAt (c.open_target.mem_nhds ht)
  have hk : K a = H y := chartInverse_forward c (P.forward i) (P.inverse i) _ hy _
  have hb : a.1 = b := by
    have h := P.inverse_projects_D hf hq i ht (ht'.symm ▸ q.map_source hs) a
    change D (B × V) B f (c.symm t) (K a) = D B B q.symm t.1 a.1 at h
    rw [hx,hk,hproj,ht'] at h
    have hq' : Function.Injective (D B B q.symm (q s)) := by
      intro z w he
      have aux (d : B) : D B B q s (D B B q.symm (q s) d) = d :=
        forward_chartInverse q hfq hq _ hs _
      rw [← aux z,← aux w,he]
    exact hq' h.symm
  have hv (w : V) : D (B × V) B f u (K (0,w)) = 0 := by
    have h := P.inverse_projects_D hf hq i ht (ht'.symm ▸ q.map_source hs) (0,w)
    change D (B × V) B f (c.symm t) (K (0,w)) = D B B q.symm t.1 0 at h
    rwa [hx,map_zero] at h
  have hφ : ContDiffAt ℝ ∞ (plot O c.symm) t :=
    (regularity_plot ho.1 c.open_target (P.inverse i)).1.contDiffAt (c.open_target.mem_nhds ht)
  have hz (w : V) : D (B × V) B (f ∘ c.symm) t (0,w) = 0 := by
    unfold D
    rw [mfderiv_comp _ ((hf _).mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))]
    change D (B × V) B f (c.symm t) (K (0,w)) = 0
    rw [hx]
    exact hv w
  have hmix (v : (B × V)) (w z : V) :
      extDeriv (plot O c.symm) t ![v,(0,w),(0,z)] = 0 :=
    hc c.symm c.target c.open_target (P.inverse i) t ht _ _ _ (hz w) (hz z)
  have ho' (v : V) : plot O c.symm t ![a,(0,v)] = 0 := by
    rw [plot_eval]
    change val O (c.symm t) ![K a,K (0,v)] = 0
    rw [hx,hk]
    exact hor y _ (hv v)
  have hu : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ r (c.symm t) := hr i _ (c.map_target ht)
  have hd : DifferentiableAt ℝ p t := (hu.comp _ hinv).contDiffAt.differentiableAt (by simp)
  have hd' : fderiv ℝ p t a = D (B × V) ℝ r u (H y) := by
    have h := mfderiv_comp t (hu.mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h a).trans ?_
    change D (B × V) ℝ r (c.symm t) (K a) = _
    rw [hx,hk]
  let d := extDeriv (P.inProduct (weightForm O r) i) t
  have changeL : relativeEval e ![b] d = d (Fin.cons a fun j => (0,e j)) := by
    let R := (LinearMap.inr ℝ B V)
    apply slots_lift_congr e R d.toAlternatingMap (fun _ : Fin 1 => (b,0)) (fun _ => a)
    intro j
    exact ⟨-a.2,Prod.ext (sub_eq_zero.mpr hb.symm) (zero_sub _)⟩
  unfold I
  rw [changeL]
  have h := mixed_weighted_power hφ a hmix ho' hd e
  rw [hd'] at h
  unfold d
  rw [weight_plot]
  change P.orientation e O i t * extDeriv (fun t => p t • exteriorPower k₀ (plot O c.symm t)) t
    (Fin.cons a fun j => (0,e j)) = _
  rw [h]
  change _ = P.orientation e O i t * exteriorPower k₀ (plot O c.symm t) _ * D (B × V) ℝ r u (H y)
  ring

end NonlinearBKNMorphism.Bochner.SubmersionAtlas
