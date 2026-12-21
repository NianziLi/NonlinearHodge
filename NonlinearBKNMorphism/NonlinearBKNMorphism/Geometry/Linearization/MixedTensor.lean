import NonlinearBKNMorphism.Geometry.Linearization.MixedDescent

/-!
# The smooth mixed pseudo-curvature tensor

Both contraction slots are intrinsic. The (1,0) slot is complex linear
and the (0,1) slot conjugate linear. Smoothness of the curvature requires
only the fields and the section, independent of the fiber connection.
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

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.ComplexGeometry.AssociatedBundle
local instance pullbackFinite : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

namespace ProductChart

variable (C : ProductChart P V)

def mixedLocal (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (u : SmoothSection B V P.f) (a b t : B) :=
  mixedPseudo (dbarCoefficient P D C.d.symm C.g C.c.symm b)
    (C.higgsLocal θ a) (t,C.localGraph u t) b

private theorem mixed_chart (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (u : SmoothSection B V P.f) (a b t : B) :
    C.mixedLocal D θ u a b t =
      chartCurvature true false (C.higgsLocal θ a) (C.field A D false b)
        (t,C.localGraph u t) 0 b := by
  unfold mixedLocal mixedPseudo chartCurvature
  have h (f : B → V) : delta true f t 0 = 0 := by
    simp [delta, splitC, coeff10]
  rw [h,zero_sub]
  unfold field
  rw [coefficient_false]
  unfold fieldBracket
  abel

private theorem local_rel (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) (a : B) : RelativeAt (C.higgsLocal θ a) (C.point u s) := by
  rw [C.point_eq hs]
  exact C.higgs_relative hθ hs a

local instance smoothMixedBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

theorem mixed_smooth (A : AlmostConnection P) (hD : Lifting D) (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) (a b : B) : ContDiffAt ℝ ∞ (C.mixedLocal D θ u a b) (C.d s) := by
  have hg := C.higgs_smooth θ (x := u.map s) hs a
  rw [← C.point_eq hs] at hg
  have hh := C.field_smooth A D hs false b
  have d := (term_smooth hg hh true 0).sub (term_smooth hh hg false b)
  have g : ContDiffAt ℝ ∞ (fun y => (y,C.localGraph u y)) (C.d s) :=
    contDiffAt_id.prodMk (C.graph_smooth hs)
  apply (d.comp (C.d s) g).congr_of_eventuallyEq
  filter_upwards [C.graph_near hs] with y hy
  have h := curvature_real (C.local_rel hθ hy.1 a)
    (C.field_relative (A := A) (D := D) hy.1 false hD b) true false 0 b
  rw [hy.2] at h
  exact (C.mixed_chart A D θ u a b y).trans h

private theorem left (A : AlmostConnection P) (D : QuotientDbar P) (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) (a b c : B) (r : ℂ) :
    C.mixedLocal D θ u (a+b) c (C.d s) =
      C.mixedLocal D θ u a c (C.d s) + C.mixedLocal D θ u b c (C.d s) ∧
    C.mixedLocal D θ u (r • b) c (C.d s) = r • C.mixedLocal D θ u b c (C.d s) := by
  let G := C.field A D false c
  let T := C.higgsLocal θ
  have e : ∀ᶠ y in 𝓝 (C.point u s),
      T (a+b) y = T a y + T b y ∧ T (r • b) y = r • T b y :=
    (C.c.open_target.eventually_mem (C.in_target hs)).mono fun _ hy => C.higgs_linear θ hy a b r
  have h₁ := curvature_add (G := G) (H' := T (a+b)) false true c 0 0
    (C.local_rel hθ hs a) (C.local_rel hθ hs b) (e.mono fun _ he => he.1)
  have h₂ := curvature_smul (G := G) (H' := T (r • b)) false true c 0 r
    (C.local_rel hθ hs b) (e.mono fun _ he => he.2)
  rw [zero_add] at h₁
  rw [smul_zero] at h₂
  have eq (v : B) : C.mixedLocal D θ u v c (C.d s) =
      -chartCurvature false true G (T v) (C.point u s) c 0 :=
    (C.mixed_chart A D θ u v c (C.d s)).trans (curvature_swap _ _ _ _)
  rw [eq,eq,eq,eq,h₁,h₂,smul_neg,neg_add]
  exact ⟨rfl,rfl⟩

private theorem right (A : AlmostConnection P) (hD : Lifting D) (θ : AlmostHiggsField P)
    (hs : s ∈ C.domain u) (a b c : B) (r : ℂ) :
    C.mixedLocal D θ u a (b+c) (C.d s) =
      C.mixedLocal D θ u a b (C.d s) + C.mixedLocal D θ u a c (C.d s) ∧
    C.mixedLocal D θ u a (r • c) (C.d s) = twist false r • C.mixedLocal D θ u a c (C.d s) := by
  let H := C.field A D false
  have e : ∀ᶠ y in 𝓝 (C.point u s),
      H (b+c) y = H b y + H c y ∧ H (r • c) y = twist false r • H c y := by
    filter_upwards [C.c.open_target.eventually_mem (C.in_target hs),
      continuousAt_fst.eventually (C.d.open_target.eventually_mem
        (C.d.map_source (C.in_base hs)))] with y hy he
    exact coefficient_linear A D (C.cr _ (C.c.map_target hy)) (C.inv_complex he) false b c r
  simp only [C.mixed_chart A D]
  exact ⟨curvature_add true false 0 b c
    (C.field_relative (A := A) (D := D) hs false hD b)
    (C.field_relative (A := A) (D := D) hs false hD c) (e.mono fun _ he => he.1),
    curvature_smul true false 0 c r (C.field_relative (A := A) (D := D) hs false hD c)
      (e.mono fun _ he => he.2)⟩

/-- Interpret the mixed curvature on the original tangent spaces. -/
def mixedBilinear (A : AlmostConnection P) (hD : Lifting D) (hθ : RelativeField θ)
    (hs : s ∈ C.domain u) :
    B →ₛₗ[twist true] B →ₛₗ[twist false] P.T10 (u.map s) where
  toFun a :=
    { toFun := C.mixedAt D θ hs a
      map_add' b c := by
        let E := C.baseFrame (C.in_base hs)
        have h := (C.right A hD θ hs (E a) (E b) (E c) 1).1
        change (C.frame (x := u.map s) hs).symm (C.mixedLocal D θ u (E a) (E (b+c)) (C.d s)) = _
        rw [map_add,h,map_add]
        rfl
      map_smul' r b := by
        let E := C.baseFrame (C.in_base hs)
        have h := (C.right A hD θ hs (E a) 0 (E b) r).2
        change (C.frame (x := u.map s) hs).symm (C.mixedLocal D θ u (E a) (E (r • b)) (C.d s)) = _
        rw [map_smul,h,map_smul]
        rfl }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    let E := C.baseFrame (C.in_base hs)
    have h := (C.left A D hθ hs (E a) (E b) (E c) 1).1
    change (C.frame (x := u.map s) hs).symm (C.mixedLocal D θ u (E (a+b)) (E c) (C.d s)) = _
    rw [map_add,h,map_add]
    rfl
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    let E := C.baseFrame (C.in_base hs)
    have h := (C.left A D hθ hs 0 (E a) (E c) r).2
    change (C.frame (x := u.map s) hs).symm (C.mixedLocal D θ u (E (r • a)) (E c) (C.d s)) = _
    rw [map_smul,h,map_smul]
    rfl

end ProductChart

namespace PseudoCurvature

variable (u : SmoothSection B V P.f) (A : AlmostConnection P) (hD : Lifting D)
    (hθ : RelativeField θ)

/-- The canonical mixed pseudo-curvature restricted along the section. -/
def mixed : Charts.TypedTensor P u true false :=
  fun s => (product_at P (u.map s)).choose.mixedBilinear A hD hθ
    (show s ∈ (product_at P (u.map s)).choose.domain u from (product_at P (u.map s)).choose_spec)

/-- The chosen chart drops out. An auxiliary fiber connection suffices
for the proof and plays no role in the definition. -/
theorem mixed_eq (N : FiberConnection P) (C : ProductChart P V)
    (hs : s ∈ C.domain u) (a b : B) :
    mixed u A hD hθ s a b = C.mixedAt D θ hs a b :=
  (product_at P (u.map s)).choose.mixed_agrees C A hD N hθ
    (show s ∈ (product_at P (u.map s)).choose.domain u from (product_at P (u.map s)).choose_spec)
    hs a b

theorem mixed_read (N : FiberConnection P) (C : ProductChart P V)
    (hs : s ∈ C.domain u) (a b : B) :
    C.frame (x := u.map s) hs (mixed u A hD hθ s a b) =
      C.mixedLocal D θ u (C.baseFrame (C.in_base hs) a) (C.baseFrame (C.in_base hs) b)
        (C.d s) := by
  rw [mixed_eq u A hD hθ N C hs a b]
  exact LinearEquiv.apply_symm_apply _ _

theorem mixed_section (N : FiberConnection P) (C : ProductChart P V)
    (hs : s ∈ C.domain u) (a b : B) :
    C.derivativeAt D N θ hs a b +
      N.linearized hθ (u.map s) a (Sections.dbar P u D s (baseBar b)) =
      mixed u A hD hθ s a b :=
  (C.mixed_intrinsic D N hθ hs a b).trans (mixed_eq u A hD hθ N C hs a b).symm

end PseudoCurvature
end NonlinearBKNMorphism.Linearization.Curved
