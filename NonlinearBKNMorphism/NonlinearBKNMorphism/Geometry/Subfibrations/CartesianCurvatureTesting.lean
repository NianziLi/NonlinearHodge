import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHiggsBracket
import NonlinearBKNMorphism.Geometry.Correspondence.BundleContinuity
import NonlinearBKNMorphism.Geometry.Linearization.RealFlatAxes

/-!
# Testing curvature on a dense collection of fibers

Each component of the real and the pseudo-curvature is a continuous
vertical vector field wherever the chosen base chart is defined. The
local sections through a point of the bundle suffice for dense testing.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

local instance tstSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance tstSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

open Graphs VectorField
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Coupling Coupling.Global

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IS" => 𝓘(ℝ,B)
local notation "TX" => TangentBundle IX X
local notation "F" => B × V

variable (H : RealConnection B V P.f) (θ : AlmostHiggsField P)

inductive Part
  | real
  | dbar
  | mixed
  | commute

def component (k : Part) (s : S) (a b : B) (x : X) : TangentSpace IX x :=
  match k with
  | .real => curvatureAxis H s a b x
  | .dbar => curvatureAxis H s a b x - curvatureAxis H s (Complex.I • a) (Complex.I • b) x +
      (inducedJ P H).J x (curvatureAxis H s (Complex.I • a) b x +
        curvatureAxis H s a (Complex.I • b) x)
  | .mixed => mlieBracket IX (horizontalAxis H s a) (higgsAxis θ s b) x +
      (inducedJ P H).J x (mlieBracket IX (horizontalAxis H s (Complex.I • a)) (higgsAxis θ s b) x)
  | .commute => mlieBracket IX (higgsAxis θ s a) (higgsAxis θ s b) x

def vanishes (k : Part) : Prop :=
  ∀ s x, P.f x ∈ (chartAt B s).source → ∀ a b, component P H θ k s a b x = 0

theorem pseudoFlat_iff_parts :
    PseudoFlat H θ ↔
      vanishes P H θ .dbar ∧ vanishes P H θ .mixed ∧ vanishes P H θ .commute :=
  ⟨fun h => ⟨h.dbar,h.mixed,h.commute⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

variable {s : S} {x : X}
set_option maxHeartbeats 1600000

theorem component_vertical (hx : P.f x ∈ (chartAt B s).source) (k : Part) (a b : B) :
    realD F B P.f x (component P H θ k s a b x) = 0 := by
  have hn := (P.smooth x).continuousAt.eventually ((chartAt B s).open_source.eventually_mem hx)
  have hp (a : B) : ∀ᶠ y in 𝓝 x,
      Global.D F B (chartAt B s ∘ P.f) y (horizontalAxis H s a y) = a := by
    filter_upwards [hn] with y hy
    have hm : MDifferentiableAt IS IS (chartAt B s) (P.f y) :=
      (mdifferentiable_chart s).mdifferentiableAt hy
    have hm' := mfderiv_comp y hm ((P.smooth y).mdifferentiableAt (by simp))
    have hr : Global.D F B P.f y (horizontalAxis H s a y) = baseAxis s a (P.f y) := H.right _ _
    refine (DFunLike.congr_fun hm' (horizontalAxis H s a y)).trans ?_
    change Global.D B B (chartAt B s) (P.f y) (Global.D F B P.f y (horizontalAxis H s a y)) = a
    rw [hr]
    exact Bochner.MetricTensor.forward_chartInverse (chartAt B s)
      contMDiffOn_chart contMDiffOn_chart_symm _ hy a
  have hv (a : B) : ∀ᶠ y in 𝓝 x,
      Global.D F B (chartAt B s ∘ P.f) y (higgsAxis θ s a y) = 0 := by
    filter_upwards [hn] with y hy
    have hm : MDifferentiableAt IS IS (chartAt B s) (P.f y) :=
      (mdifferentiable_chart s).mdifferentiableAt hy
    have hm' := mfderiv_comp y hm ((P.smooth y).mdifferentiableAt (by simp))
    refine (DFunLike.congr_fun hm' (higgsAxis θ s a y)).trans ?_
    change realD B B (chartAt B s) (P.f y) (realD F B P.f y (higgsAxis θ s a y)) = 0
    rw [higgs_axis_vertical,map_zero]
  have hm (a : B) := bracket_vertical_of_constant (H := horizontalAxis H s a)
    (Y := higgsAxis θ s b) P.smooth hx (horizontal_smooth (P := P) (K := H) hx a)
    (higgs_axis_smooth P H θ hx b) (hp a) (hv b)
  have hj (v : TangentSpace IX x) : Global.D F B P.f x ((inducedJ P H).J x v) =
      Complex.I • Global.D F B P.f x v := (inducedJ P H).base x v
  change Global.D F B P.f x _ = 0
  cases k
  · exact curvature_vertical_at P H hx a b
  · unfold component
    erw [map_add,map_sub,hj,map_add]
    simp only [curvature_vertical_at P H hx,sub_zero,add_zero,smul_zero]
  · unfold component
    erw [map_add,hj,hm,hm,smul_zero,zero_add]
  · exact bracket_vertical_of_constant (H := higgsAxis θ s a) (Y := higgsAxis θ s b)
      P.smooth hx (higgs_axis_smooth P H θ hx a) (higgs_axis_smooth P H θ hx b)
      (hv a) (hv b)

theorem component_continuous (hx : P.f x ∈ (chartAt B s).source) (k : Part) (a b : B) :
    ContinuousAt (fun y => (⟨y,component P H θ k s a b y⟩ : TX)) x := by
  let _ : IsManifold IX (minSmoothness ℝ 2) X := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
    infer_instance
  let _ : IsManifold IX ((⊤ : ℕ∞) + 1) X := by simp; infer_instance
  let R := (y : X) → TangentSpace IX y
  let c (U : R) := ContinuousAt (fun y => (⟨y,U y⟩ : TX)) x
  let d (U : R) := ContMDiffAt IX (ModelWithCorners.prod IX IX) ∞ (fun y => (⟨y,U y⟩ : TX)) x
  have bracket (U W : R) (h : d U) (l : d W) : c (mlieBracket IX U W) := by
    unfold d at h l
    exact (h.mlieBracket_vectorField l (m := ⊤) (n := ⊤)
      (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance])).continuousAt
  have add (U W : R) (h : c U) (l : c W) : c (fun y => U y + W y) := by
    unfold c at h l ⊢
    erw [Bochner.continuousAt_tangent_iff (a := fun y : X => y) (B := B) (V := V) continuousAt_id] at h l ⊢
    simp only [map_add]
    exact h.add l
  have sub (U W : R) (h : c U) (l : c W) : c (fun y => U y - W y) := by
    unfold c at h l ⊢
    erw [Bochner.continuousAt_tangent_iff (a := fun y : X => y) (B := B) (V := V) continuousAt_id] at h l ⊢
    simp only [map_sub]
    exact h.sub l
  have rot (U : R) (h : c U) : c (fun y => (inducedJ P H).J y (U y)) :=
    (continuous_inducedJ P H).continuousAt.comp h
  have ha (a : B) : d (horizontalAxis H s a) := horizontal_smooth (P := P) (K := H) hx a
  have ht (a : B) : d (higgsAxis θ s a) := higgs_axis_smooth P H θ hx a
  have hc (a b : B) : c (curvatureAxis H s a b) := bracket _ _ (ha a) (ha b)
  cases k
  · exact hc a b
  · exact add _ _ (sub _ _ (hc a b) (hc (Complex.I • a) (Complex.I • b)))
      (rot _ (add _ _ (hc (Complex.I • a) b) (hc a (Complex.I • b))))
  · exact add _ _ (bracket _ _ (ha a) (ht b)) (rot _ (bracket _ _ (ha (Complex.I • a)) (ht b)))
  · exact bracket _ _ (ht a) (ht b)

theorem component_dense {U : Set S} (hd : Dense U) (k : Part)
    (h : ∀ s x, P.f x ∈ U → P.f x ∈ (chartAt B s).source →
      ∀ a b, component P H θ k s a b x = 0) :
    vanishes P H θ k := by
  intro s x hx a b
  let v := component P H θ k s a b
  have hc : ContinuousAt (fun y => (⟨y,v y⟩ : TX)) x :=
    component_continuous P H θ hx k a b
  erw [Bochner.continuousAt_tangent_iff (a := fun y : X => y) (B := B) (V := V) continuousAt_id] at hc
  change ContinuousAt (fun y => chartD B V x y (v y)) x at hc
  by_contra hn
  have hk : chartD B V x x (v x) ≠ 0 := by
    intro e
    apply hn
    exact (show chartD B V x x (v x) = v x from Associated.chart_self _ _).symm.trans e
  obtain ⟨d,hd'⟩ := bundle_coordinates P (P.f x) ⟨x,rfl⟩
  obtain ⟨z,hz,he⟩ := hd'.self_of_nhds
  have hl := ((d.c.smooth_lift z hz).contMDiffAt (d.c.baseOpen.mem_nhds d.c.mem)).continuousAt
  have e : ∀ᶠ q in 𝓝 (P.f x), chartD B V x (d.c.lift z q) (v (d.c.lift z q)) ≠ 0 :=
    hl.eventually (show ∀ᶠ y in 𝓝 (d.c.lift z (P.f x)), chartD B V x y (v y) ≠ 0 by
      rw [he]; exact hc.eventually_ne hk)
  obtain ⟨q,hq,hc',hdq,heq⟩ := hd.inter_nhds_nonempty
    (((chartAt B s).open_source.eventually_mem hx).and
      ((d.c.baseOpen.eventually_mem d.c.mem).and e))
  have hr : P.f (d.c.lift z q) = q := d.c.right_lift z hz hdq
  have zero : v (d.c.lift z q) = 0 := h s _ (by rwa [hr]) (by rwa [hr]) a b
  exact heq ((congrArg (chartD B V x (d.c.lift z q)) zero).trans (map_zero _))

end NonlinearBKNMorphism.Subfibrations.Cartesian
