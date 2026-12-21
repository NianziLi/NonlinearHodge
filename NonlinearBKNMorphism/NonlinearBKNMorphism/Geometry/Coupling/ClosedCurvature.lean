import NonlinearBKNMorphism.Geometry.Coupling.ProperComoment
import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureComoment

/-!
# Curvature Hamiltonians from a closed inducing form

Evaluating the inducing form on two horizontal coordinate lifts gives
a primitive on each fiber. Cartan's identity applied to these lifts and
a vertical extension fixes the sign of the primitive.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance closedFormBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance closedFormRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local notation "E" => B × V

section Pair

open Bundle

variable {A M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace M] [ChartedSpace A M]
    [IsManifold 𝓘(ℝ,A) ∞ M] {x : M} {W : Subfibrations.TwoForm A M}
    {U T : (y : M) → TangentSpace 𝓘(ℝ,A) y}

theorem smooth_pair_at (hw : Subfibrations.SmoothTwo W)
    (hu : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,U y⟩ : TangentBundle 𝓘(ℝ,A) M)) x)
    (ht : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,T y⟩ : TangentBundle 𝓘(ℝ,A) M)) x) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (fun y => val W y ![U y,T y]) x := by
  let c := chartAt A x
  have hx : x ∈ c.source := mem_chart_source _ _
  have cf : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c c.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hc := cf.contMDiffAt (c.open_source.mem_nhds hx)
  have vel (R : (y : M) → TangentSpace 𝓘(ℝ,A) y)
      (hR : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
        (fun y => (⟨y,R y⟩ : TangentBundle 𝓘(ℝ,A) M)) x) :
      ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (fun y => D A A c y (R y)) x := by
    have d := hc.contMDiffAt_tangentMap (X := ⟨x,R x⟩) (m := ∞) (by simp)
    have h := d.comp (f := fun y => (⟨y,R y⟩ : TangentBundle 𝓘(ℝ,A) M)) x hR
    simpa only [trivializationAt_model_space_apply] using!
      (contMDiffAt_totalSpace_iff.mp h).2
  have hp := ((regularity_plot hw c.open_target ci).1.contDiffAt
    (c.open_target.mem_nhds (c.map_source hx))).contMDiffAt.comp x hc
  have h := ((pairMap.contMDiff.contMDiffAt.comp x hp).clm_apply (vel U hu)).clm_apply
    (vel T ht)
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change val W y ![U y,T y] =
    plot W c.symm (c y) ![D A A c y (U y),D A A c y (T y)]
  have back (v : A) : D A A c.symm (c y) (D A A c y v) = v :=
    chartInverse_forward c cf ci y hy v
  rw [plot_eval]
  erw [back (U y),back (T y),c.left_inv hy]

end Pair

private theorem axis_projected {s : S} {y : X} (hy : P.f y ∈ (chartAt B s).source) (a : B) :
    D E B (chartAt B s ∘ P.f) y (horizontalAxis H s a y) = a := by
  have hm : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B s) (P.f y) :=
    (mdifferentiable_chart s).mdifferentiableAt hy
  have hm' := mfderiv_comp y hm ((P.smooth y).mdifferentiableAt (by simp))
  have hr : D E B P.f y (horizontalAxis H s a y) = baseAxis s a (P.f y) := H.right _ _
  refine (DFunLike.congr_fun hm' (horizontalAxis H s a y)).trans ?_
  change D B B (chartAt B s) (P.f y) (D E B P.f y (horizontalAxis H s a y)) = a
  rw [hr]
  exact forward_chartInverse (chartAt B s) contMDiffOn_chart contMDiffOn_chart_symm _ hy a

theorem curvature_vertical_at {s : S} {x : X}
    (hx : P.f x ∈ (chartAt B s).source) (a b : B) :
    D E B P.f x (curvatureAxis H s a b x) = 0 := by
  have hn := (P.smooth x).continuousAt.eventually ((chartAt B s).open_source.eventually_mem hx)
  exact bracket_vertical_of_constant (H := horizontalAxis H s a) (Y := horizontalAxis H s b)
    P.smooth hx (horizontal_smooth (P := P) (K := H) hx a)
      (horizontal_smooth (P := P) (K := H) hx b)
    (hn.mono fun _ h => axis_projected P H h a) (hn.mono fun _ h => axis_projected P H h b)

variable {Ω : Subfibrations.TwoForm (B × V) X}

def curvaturePrimitive (Ω : Subfibrations.TwoForm (B × V) X) (s : S) (a b : B) : X → ℝ :=
  -(fun x => val Ω x ![horizontalAxis H s a x,horizontalAxis H s b x])

theorem closed_curvature_primitive
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hw : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    {s : S} {x : X} (hx : P.f x ∈ (chartAt B s).source) (a b : B) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (curvaturePrimitive P H Ω s a b) x ∧
    ∀ v : E, D E B P.f x v = 0 →
      D E ℝ (curvaturePrimitive P H Ω s a b) x v =
        -val Ω x ![curvatureAxis H s a b x,v] := by
  let A := horizontalAxis H s a
  let C := horizontalAxis H s b
  have ha := horizontal_smooth (P := P) (K := H) hx a
  have hb := horizontal_smooth (P := P) (K := H) hx b
  refine ⟨(smooth_pair_at (U := A) (T := C) hw ha hb).neg,?_⟩
  intro v hv
  obtain ⟨T,ht,hT,hv'⟩ := extend_vertical H x v hv
  have hn := (P.smooth x).continuousAt.eventually ((chartAt B s).open_source.eventually_mem hx)
  have hz : ∀ᶠ y in 𝓝 x, D E B (chartAt B s ∘ P.f) y (T y) = 0 := by
    filter_upwards [hn,hv'] with y hy h
    have hm : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B s) (P.f y) :=
      (mdifferentiable_chart s).mdifferentiableAt hy
    refine (DFunLike.congr_fun (mfderiv_comp y hm ((P.smooth y).mdifferentiableAt
      (by simp))) (T y)).trans ?_
    change D B B (chartAt B s) (P.f y) (D E B P.f y (T y)) = 0
    rw [h,map_zero]
  have h₁ := bracket_vertical_of_constant (H := C) (Y := T)
    P.smooth hx hb hT (hn.mono fun _ h => axis_projected P H h b) hz
  have h₂ := bracket_vertical_of_constant (H := T) (Y := A)
    P.smooth hx hT ha hz (hn.mono fun _ h => axis_projected P H h a)
  have orth (y : X) (u : B) (v : E) (h : D E B P.f y v = 0) :
      val Ω y ![horizontalAxis H s u y,v] = 0 := ind.orthogonal y _ ⟨v,h⟩
  have swap (y : X) (u : B) (v : E) (h : D E B P.f y v = 0) :
      val Ω y ![v,horizontalAxis H s u y] = 0 :=
    (swap_two _ _ _).trans (by rw [orth y u v h,neg_zero])
  have hz₁ : (fun y => val Ω y ![C y,T y]) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    hv'.mono fun y h => orth y b _ h
  have hz₂ : (fun y => val Ω y ![T y,A y]) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    hv'.mono fun y h => swap y a _ h
  have d₁ := hz₁.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  have d₂ := hz₂.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_const] at d₁ d₂
  have d := closed_cartan (U := A) (V := C) (Z := T) hw hc ha hb hT
  rw [show D E ℝ (fun y => val Ω y ![C y,T y]) x (A x) = 0 from
    DFunLike.congr_fun d₁ _,show D E ℝ (fun y => val Ω y ![T y,A y]) x (C x) = 0 from
    DFunLike.congr_fun d₂ _,swap x a _ h₁,swap x b _ h₂,ht,
    zero_add,zero_add,sub_zero,sub_zero,sub_eq_zero] at d
  unfold curvaturePrimitive D
  rw [mfderiv_neg]
  exact congrArg Neg.neg d

end NonlinearBKNMorphism.Coupling.Global
