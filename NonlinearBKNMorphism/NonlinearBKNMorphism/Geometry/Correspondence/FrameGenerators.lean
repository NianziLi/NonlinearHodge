import NonlinearBKNMorphism.Geometry.Correspondence.GeneratorSmooth
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicRelativeAtlas

/-!
# The generators in a local real frame of vertical fields

In the local expression for an adapted metric the two Higgs fields
have coefficients a and −conj a in a common real frame. Only the direct
image section property of the frame and smoothness of the coefficient
one-forms enter here. Independence, the Killing condition and the
Hamiltonian condition play no role in this regularity argument.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {U : Opens (B × F)} {ι : Type j} {x : X}

local notation "E" => B × V
local notation "G" => B × F
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IG" => 𝓘(ℝ,B × F)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


open scoped ComplexConjugate
open private HolomorphicAxes.coord HolomorphicAxes.coord_diff from
  NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

variable {θ : AlmostHiggsField P}
  {θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y}

set_option maxHeartbeats 1100000

/-- The local expansion supplied by an adapted metric. Frames are
sections of the vertical direct image over their own base patches. -/
def FrameExpansion (P : ComplexFiberBundleOver B V X S Y) (θ : AlmostHiggsField P)
    (θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y) : Prop :=
  ∀ x : S, ∃ O : Opens S, x ∈ O ∧ ∃ (n : ℕ) (W : Fin n → P.OnPreimage O),
    (∀ i, P.IsSection O (W i)) ∧ ∃ a : Fin n → S → B →ₗ[ℂ] ℂ,
      (∀ (i : Fin n) (s : S) (b : B) (r : S), r ∈ O → r ∈ (chartAt B s).source →
        ContMDiffAt IB 𝓘(ℝ,ℂ) ∞ (fun t => a i t (baseAxis s b t)) r) ∧
      ∀ (y : X) (hy : P.f y ∈ O) (b : B),
        θ.field y b = ∑ i, a i (P.f y) b • W i y hy ∧
        θbar y (baseBar b) = ∑ i, -conj (a i (P.f y) b) • W i y hy

namespace FrameExpansion

private theorem real_coefficient (a : ℂ) :
    (2 : ℂ)⁻¹ * (a - -conj a) = a.re := by
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  ring

private def realProjection (P : ComplexFiberBundleOver B V X S Y) (y : X) :
    P.T10 y →ₗ[ℝ] RealT B V y where
  toFun v := vr v.val
  map_add' v w := by rw [Submodule.coe_add,vr_add]
  map_smul' r v := by
    rw [← Complex.coe_smul,Submodule.coe_smul,vr_smul,Complex.ofReal_re,Complex.ofReal_im,
      zero_smul,sub_zero]
    rfl

variable (h : FrameExpansion P θ θbar)
include h

/-- The real part of the coefficients describes the generator as a
smooth sum of local representatives of the frame sections. -/
theorem real_expansion (s : S) (b : B) (hx : P.f x ∈ (chartAt B s).source) :
    ∃ (n : ℕ) (W : Fin n → (y : X) → P.T10 y) (a : Fin n → S → ℝ),
      (∀ i, SmoothComplexAt B V (fun y => (W i y).val) x ∧
        P.FiberwiseHolomorphicAt (W i) x) ∧
      (∀ i, ContMDiffAt IB 𝓘(ℝ,ℝ) ∞ (a i) (P.f x)) ∧
      ∀ᶠ y in 𝓝 x, realGenerator θ θbar s b y =
        ∑ i, a i (P.f y) • vr (W i y).val := by
  obtain ⟨O,ho,n,Z,hz,c,hc,hv⟩ := h (P.f x)
  choose W hW hH T hT hX he using fun i => hz i x ho
  let a := fun i t => (c i t (baseAxis s b t)).re
  refine ⟨n,W,a,fun i => ⟨hW i,hH i⟩,fun i => ?_,?_⟩
  · exact (Complex.reCLM.contDiff.contMDiff _).comp _ (hc i s b _ ho hx)
  have hm : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ T i :=
    eventually_all.mpr fun i => (hT i).eventually_mem (hX i)
  filter_upwards [hm,(P.smooth x).continuousAt.preimage_mem_nhds
    (O.isOpen.mem_nhds ho)] with y hy hfy
  let v := baseAxis s b (P.f y)
  have h₁ := hv y hfy v
  have h₂ : Hamiltonian.intrinsic θ θbar y v = ∑ i, a i (P.f y) • W i y := by
    rw [Hamiltonian.intrinsic,h₁.1,h₁.2,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i y (hy i) hfy,← sub_smul,smul_smul,real_coefficient,Complex.coe_smul]
  change realProjection P y (Hamiltonian.intrinsic θ θbar y v) = _
  rw [h₂,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (realProjection P y) _ _

theorem regular : SmoothGenerators P θ θbar := by
  intro s b x hx
  obtain ⟨n,W,a,hW,ha,he⟩ := h.real_expansion s b hx
  let d := fun i y => a i (P.f y) • chartD B V x y (vr (W i y).val)
  have hd : ContMDiffAt IX IX ∞ (fun y => ∑ i, d i y) x :=
    contMDiffAt_finsetSum (f := d) fun i _ => ((ha i).comp x (P.smooth x)).smul (hW i).1.1
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  rw [hy,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (chartD B V x y) _ _

theorem smooth : SmoothConjugateField P θbar := h.regular.conjugate

end FrameExpansion

section Reading

variable (q : AdaptedCoordinates (P := P) H x U ι)

private def frameRead (R : (y : X) → P.T10 y) (z : F) : F :=
  let y := q.charts.p q.index (q.point.1,z)
  (D E G (q.charts.p q.index).symm y (vr (R y).val)).2

/-- The real vertical part of a direct-image section, expressed in the
chosen fiber chart, is holomorphic. Only a smooth local representative
at the center of the chart is required. -/
private theorem frameRead_hol (R : (y : X) → P.T10 y)
    (hs : SmoothComplexAt B V (fun y => (R y).val) x)
    (hh : P.FiberwiseHolomorphicAt R x) :
    DifferentiableAt ℂ (q.frameRead R) q.point.2 := by
  let i := q.index
  let t := q.point
  let r := fun y => vr (R y).val
  let g := fun a => (HolomorphicAxes.coord q.charts i r a).2
  have hr : SmoothTangentAt B V r (q.charts.p i t) := by
    rw [show q.charts.p i t = x from q.at_center]
    exact hs.1
  have hd : DifferentiableAt ℝ g t :=
    (HolomorphicAxes.coord_diff q.charts i q.mem hr).snd
  have hmem := q.product_mem i q.mem
  have hread : ∀ᶠ y in 𝓝 (q.charts.p i t),
      readCoord (fiberComponentD B V (q.productChart i).g y) (R y).val =
        g ((q.productChart i).c y) := by
    filter_upwards [(q.productChart i).c.open_source.mem_nhds hmem] with y hy
    have h : readCoord (fiberComponentD B V (q.productChart i).g y) (R y).val =
        fiberComponentD B V (q.productChart i).g y (r y) := by
      unfold r
      obtain ⟨v,hv⟩ := (R y).property
      rw [hv]
      exact (q.productChart i).coordinate_graph hy v
    rw [h]
    have h₁ := q.read_snd i hy.1 (r y)
    unfold g HolomorphicAxes.coord
    change _ = (D E G (q.charts.p i).symm (q.charts.p i ((q.charts.p i).symm y))
      (r (q.charts.p i ((q.charts.p i).symm y)))).2
    rw [(q.charts.p i).right_inv hy.1]
    exact h₁
  have hd' : DifferentiableAt ℝ g ((q.productChart i).c (q.charts.p i t)) := by
    rw [q.product_read i q.mem]
    exact hd
  have hb : P.FiberwiseHolomorphicAt R (q.charts.p i t) := by
    rwa [show q.charts.p i t = x from q.at_center]
  have h := (q.productChart i).relative_of_bracket hmem hd' hread hb
  rw [q.product_read i q.mem] at h
  exact h.fiber

theorem frame_holomorphic (h : FrameExpansion P θ θbar) (b : B) :
    DifferentiableAt ℂ (q.fiberReading (Hamiltonian.intrinsic θ θbar) b) q.point.2 := by
  let s := P.f x
  let i := q.index
  let t := q.point
  obtain ⟨n,W,a,hW,_,he⟩ := h.real_expansion (x := x) s (axisCoord s b) (mem_chart_source _ _)
  have hd : DifferentiableAt ℂ (fun z => ∑ j, (a j s : ℂ) • q.frameRead (W j) z) t.2 :=
    DifferentiableAt.fun_sum fun j _ =>
      (q.frameRead_hol (W j) (hW j).1 (hW j).2).const_smul (a j s : ℂ)
  apply hd.congr_of_eventuallyEq
  have hn : Tendsto (q.charts.p i) (𝓝 t) (𝓝 x) := by
    simpa only [i,t,q.at_center] using (q.charts.forward q.mem q.index).continuousAt.tendsto
  have ht : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually (U.isOpen.eventually_mem q.mem),
    ht.eventually (hn.eventually he)] with z hz ez
  let y := q.charts.p i (t.1,z)
  let D₀ := D E G (q.charts.p i).symm y
  have e : realGenerator θ θbar s (axisCoord s b) y =
      ∑ j, a j (P.f y) • vr (W j y).val := ez
  rw [show P.f y = s from q.center_fiber hz] at e
  rw [q.fiberReading_intrinsic hz]
  change (D₀ (realGenerator θ θbar s (axisCoord s b) y)).2 = _
  erw [e,map_sum,Prod.snd_sum]
  exact Finset.sum_congr rfl fun j _ => by
    erw [map_smul,Prod.smul_snd,Complex.coe_smul]

end Reading

theorem FrameExpansion.sections_of_charts {W : X → Opens (B × F)} {J : X → Type j}
    (h : FrameExpansion P θ θbar)
    (c : (y : X) → AdaptedCoordinates (P := P) H y (W y) (J y)) :
    GeneratorSections P θ θbar :=
  (relative_generators_iff_sections c h.smooth).mp
    ((relative_generators_iff c h.smooth).mpr
      (preserves_vertical c (fun y => (c y).frame_holomorphic h)))
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates


namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open NzLean.DifferentialGeometry.Bundle214
open Sections NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open scoped Manifold ContDiff

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y] [PreconnectedSpace Y]
  {P : ComplexFiberBundleOver B V X S Y} {θ : AlmostHiggsField P}
  {θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y}

/-- Smooth local real frames give sections of the direct image. The
adapted coordinates used for the proof are produced by the relative
complex structure itself. -/
theorem FrameExpansion.sections (h : FrameExpansion P θ θbar)
    (H : RealConnection B V P.f) : GeneratorSections P θ θbar := by
  obtain ⟨_,_,⟨c⟩⟩ := adapted_of_bundle P H
  exact h.sections_of_charts c
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
