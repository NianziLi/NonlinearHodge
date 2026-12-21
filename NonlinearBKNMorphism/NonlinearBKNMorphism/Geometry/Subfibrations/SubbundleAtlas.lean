import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFamily
import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeFrame
import NonlinearBKNMorphism.Analysis.Vanishing.ChartPrimitive

/-!
# A vector subbundle as an immersed family

Source and target trivializations are specified near every entire fiber.
The inclusion is given by an ordinary smooth matrix in these charts.
The differential, rank and relative tangent conditions are consequences.
-/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {I : TotalJ P}

namespace ImmersedFamily
local notation "D" => B × W
local notation "A" => B × V
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

/-- Trivializations near each fiber of a vector bundle inclusion.
The matrix need only be real smooth. No invariance condition is imposed. -/
structure InclusionAtlas (F : ImmersedFamily I (D) T) where
  a : S → Chart (standardJ (D) T) (D)
  e : S → Chart I.endomorphism (A)
  c : S → B → W →L[ℂ] V
  regular : ∀ s, ContDiffAt ℝ ∞ (c s) (chartAt B s s)
  cover : ∀ s w, ∃ x, P.f (F.u x) = s ∧ (a s).e x = (chartAt B s s,w)
  src : ∀ s x, P.f (F.u x) = s → x ∈ (a s).e.source
  dst : ∀ s x, P.f (F.u x) = s → F.u x ∈ (e s).e.source
  base : ∀ s x, P.f (F.u x) = s →
    ∀ᶠ y in 𝓝 (F.u x), ((e s).e y).1 = chartAt B s (P.f y)
  inclusion : ∀ s x, P.f (F.u x) = s → ∀ᶠ y in 𝓝 x,
    (e s).e (F.u y) = (((a s).e y).1, inclusionChart (c s) ((a s).e y))

namespace InclusionAtlas

variable {F : ImmersedFamily I (B × W) T}
variable (C : InclusionAtlas (W := W) (V := V) (I := I) (T := T) F) {s : S} {x : T}

def sourceD (s : S) (x : T) := realD D D (C.a s).e x
def targetD (s : S) (x : T) := realD A A (C.e s).e (F.u x)
def matrix (s : S) := C.c s (chartAt B s s)
def subspace (s : S) := (C.matrix s).toLinearMap.range

theorem base_point (h : P.f (F.u x) = s) :
    ((C.a s).e x).1 = chartAt B s s := by
  have he := congrArg Prod.fst (C.inclusion s x h).self_of_nhds
  exact he.symm.trans ((C.base s x h).self_of_nhds.trans (congrArg (chartAt B s) h))

theorem onto (h : P.f (F.u x) = s) : Function.Surjective (C.sourceD s x) := by
  have ha := C.src s x h
  have H := (C.a s).right ((C.a s).e.map_source ha)
  rw [(C.a s).e.left_inv ha] at H
  exact H.surjective

theorem injective (h : P.f (F.u x) = s) : Function.Injective (C.targetD s x) :=
  ((C.e s).left (C.dst s x h)).injective

theorem proj (h : P.f (F.u x) = s) (v : A) :
    (C.targetD s x v).1 = realD A B P.f (F.u x) v := by
  let _ := Graphs.realBaseSmooth B S
  have hd := ((C.e s).forward (F.u x) (C.dst s x h)).mdifferentiableAt one_ne_zero
  have ht : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B s) (P.f (F.u x)) := by
    rw [h]
    exact (contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := ∞) (x := s)).mdifferentiableOn
      (by simp) |>.mdifferentiableAt ((chartAt B s).open_source.mem_nhds (mem_chart_source _ _))
  have he : Prod.fst ∘ (C.e s).e =ᶠ[𝓝 (F.u x)] chartAt B s ∘ P.f := C.base s x h
  have H := realD_congr («D» := A) («A» := B) he
  rw [realD_comp (F.u x) (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst) hd,
    realD_comp (F.u x) ht (P.smooth.mdifferentiable (by simp) _),
    realD_model,hasFDerivAt_fst.fderiv] at H
  have hb : ∀ b, realD B B (chartAt B s) (P.f (F.u x)) b = b := by
    rw [h]
    exact Bochner.center_chart_derivative s
  exact (DFunLike.congr_fun H v).trans (hb _)

theorem along (h : P.f (F.u x) = s) (v : D) :
    C.targetD s x (F.du x v) = ((C.sourceD s x v).1,
      fderiv ℝ (inclusionChart (C.c s)) ((C.a s).e x) (C.sourceD s x v)) := by
  let a := (C.a s).e
  let e := (C.e s).e
  let g := fun y : D => (y.1,inclusionChart (C.c s) y)
  have hp : DifferentiableAt ℝ (C.c s) (a x).1 := by
    rw [C.base_point h]
    exact (C.regular s).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (inclusionChart (C.c s)) (a x) := by
    let r := ContinuousLinearMap.restrictScalarsL ℂ W V ℝ ℝ
    exact (((r.differentiableAt.comp _ hp).comp _ differentiableAt_fst).clm_apply
      differentiableAt_snd)
  have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := a x)).prodMk hd.hasFDerivAt
  have hf := ((C.e s).forward _ (C.dst s x h)).mdifferentiableAt one_ne_zero
  have ha := ((C.a s).forward _ (C.src s x h)).mdifferentiableAt one_ne_zero
  have he : e ∘ F.u =ᶠ[𝓝 x] g ∘ a := C.inclusion s x h
  have H := realD_congr («D» := D) («A» := A) he
  rw [realD_comp x hf (F.smooth.mdifferentiable (by simp) _),
    realD_comp x (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt) ha,
    realD_model] at H
  have H' : fderiv ℝ g (a x) = _ := hg.fderiv
  rw [H'] at H
  exact DFunLike.congr_fun H v

theorem first (h : P.f (F.u x) = s) (v : D) : (C.sourceD s x v).1 = F.π x v :=
  (congrArg Prod.fst (C.along h v)).symm.trans ((C.proj h _).trans (F.project _ _))

theorem vertical (h : P.f (F.u x) = s) (v : D) (hv : F.π x v = 0) :
    C.targetD s x (F.du x v) = (0,C.matrix s (C.sourceD s x v).2) := by
  rw [C.along h v]
  have he := (C.first h v).trans hv
  rw [show (C.a s).e x = (chartAt B s s, ((C.a s).e x).2) from Prod.ext
    (C.base_point h) rfl,show C.sourceD s x v = (0,(C.sourceD s x v).2) from Prod.ext he rfl,
    inclusion_derivative ((C.regular s).differentiableAt (by simp))]
  simp [matrix]

theorem tangent (h : P.f (F.u x) = s) (v : A) :
    F.InFiber x v ↔ (C.targetD s x v).1 = 0 ∧ (C.targetD s x v).2 ∈ C.subspace s := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [C.vertical h w hw]
    exact ⟨rfl,_,rfl⟩
  · rintro ⟨h₁,w,hw⟩
    obtain ⟨z,hz⟩ := C.onto h (0,w)
    have h₀ : F.π x z = 0 := (C.first h z).symm.trans (congrArg Prod.fst hz)
    refine ⟨z,h₀,C.injective h ?_⟩
    rw [C.vertical h z h₀,hz]
    exact Prod.ext h₁.symm hw

theorem matrix_injective (s : S) : Function.Injective (C.matrix s) := by
  obtain ⟨x,hx,_⟩ := C.cover s 0
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  obtain ⟨v,hv⟩ := C.onto hx (0,w)
  have h₀ : F.π x v = 0 := (C.first hx v).symm.trans (congrArg Prod.fst hv)
  have hz : F.du x v = 0 := C.injective hx (by
    rw [C.vertical hx v h₀,hv]
    exact (Prod.ext (rfl : (0:B) = 0) hw).trans (map_zero (C.targetD s x)).symm)
  have hv₀ : v = 0 := F.injective x (hz.trans (map_zero _).symm)
  exact (congrArg Prod.snd hv).symm.trans (by rw [hv₀,map_zero]; rfl)

theorem rank (s : S) : Module.finrank ℂ (C.subspace s) = Module.finrank ℂ W :=
  (LinearEquiv.ofInjective (C.matrix s).toLinearMap (C.matrix_injective s)).finrank_eq.symm

end InclusionAtlas
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
