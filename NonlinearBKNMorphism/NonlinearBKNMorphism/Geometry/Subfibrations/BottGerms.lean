import NonlinearBKNMorphism.Geometry.Subfibrations.BottImmersion

/-!
Evaluation of the projected Lie bracket on a field along an immersion.
Only co-ordinates on the target are fixed. The input vector and all
derivatives on the source use the original manifold.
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

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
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
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)



open Bott
local notation "L" => B × V
local notation "ii" => Complex.I

variable (F)

def ambientPoint (x : T) := chartAt L (F.u x) (F.u x)
def ambientVector (x : T) (v : E) := read B V (F.u x) (F.u x) (F.du x v)

def alongField (x : T) (v : E) (Y : (L) → (L)) (A : T → (L)) : L :=
  Coupling.Global.D E (L) A x v - fderiv ℝ Y (F.ambientPoint x) (A x)

/-- Real representative of the projected complexified bracket in the
ambient tangent chart. Both slots are normalized by a factor 1/2. -/
def bracketField (Z : ∀ t, P.T10 (F.u t)) (x : T) (v : E) (Y H : (L) → (L)) : L :=
  let A := F.realPart (F.u x) Z
  let C := F.imagPart (F.u x) Z
  (4 : ℝ)⁻¹ • (F.alongField x v Y A - F.alongField x (ii • v) H C +
    Jmatrix D (F.u x) (F.ambientPoint x)
      (F.alongField x v Y C + F.alongField x (ii • v) H A))

/-- Pointwise evaluation of the Bott operator. It is stated for every
ambient extension of the prescribed (0,1) vector, so the value is
independent of that extension. -/
def IsBott (Z : ∀ t, P.T10 (F.u t)) (x : T) (v : E) (z : P.T10 (F.u x)) : Prop :=
  ∀ Y H : (L) → (L), DifferentiableAt ℝ Y (F.ambientPoint x) →
    F.ambientVector x v = Y (F.ambientPoint x) →
    (∀ᶠ q in 𝓝 (F.ambientPoint x), H q = Jmatrix D (F.u x) q (Y q)) →
    F.bracketField Z x v Y H = read B V (F.u x) (F.u x) (F.rep x z)

omit [IsScalarTower ℝ ℂ E] in
theorem bott_unique {Z : ∀ t, P.T10 (F.u t)} {x : T} {v : E} {z z' : P.T10 (F.u x)}
    (h : F.IsBott Z x v z) (h' : F.IsBott Z x v z') : z = z' := by
  let Y := fun _ : (L) => F.ambientVector x v
  let H := fun q => Jmatrix D (F.u x) q (Y q)
  have hY : DifferentiableAt ℝ Y (F.ambientPoint x) := differentiableAt_const _
  have hH : ∀ᶠ q in 𝓝 (F.ambientPoint x), H q = Jmatrix D (F.u x) q (Y q) :=
    Eventually.of_forall fun _ => rfl
  have e := (h Y H hY rfl hH).symm.trans (h' Y H hY rfl hH)
  have hinj : Function.Injective (read B V (F.u x) (F.u x)) :=
    Function.LeftInverse.injective (ret_read B V _ _ (mem_chart_source L (F.u x)))
  exact F.rep_injective _ (hinj e)

omit [IsScalarTower ℝ ℂ E] in
theorem imagPart_diff (Z : ∀ t, P.T10 (F.u t)) {x : T}
    (hd : MDifferentiableAt IE IX (F.realPart (F.u x) Z) x) :
    MDifferentiableAt IE IX (F.imagPart (F.u x) Z) x := by
  let o := F.u x
  let c := chartAt L o
  have hx : F.u x ∈ c.source := mem_chart_source L _
  have he : F.imagPart o Z =ᶠ[𝓝 x] fun t =>
      -(Jmatrix D o (c (F.u t)) (F.realPart o Z t)) := by
    filter_upwards [(F.smooth x).continuousAt.eventually (c.open_source.eventually_mem hx)]
      with t ht
    unfold imagPart realPart
    obtain ⟨v,hv⟩ := (Z t).property
    rw [hv]
    change read B V o (F.u t) (-(P.J _ v).val) =
      -(Jmatrix D o (chartAt L o (F.u t)) (read B V o (F.u t) v.val))
    rw [Jmatrix_read D o _ ht v.val,(dolbeaultJ P D).vertical]
    exact map_neg _ _
  have hc : MDifferentiableAt IX IX c (F.u x) := (mdifferentiable_chart _).mdifferentiableAt hx
  have hj : MDifferentiableAt IE 𝓘(ℝ,(L) →L[ℝ] (L)) (fun t => Jmatrix D o (c (F.u t))) x :=
    ((Jmatrix_smooth D o).differentiableAt (by simp)).mdifferentiableAt.comp x
      (hc.comp x ((F.smooth x).mdifferentiableAt (by simp)))
  exact (hj.clm_apply hd).neg.congr_of_eventuallyEq he

namespace FamilyChart
variable {F} (a : F.FamilyChart R) {y : R}
omit [IsScalarTower ℝ ℂ R] [IsScalarTower ℝ ℂ E]

theorem alongField_eq (hy : y ∈ a.c.target) (w : R) (Y : (L) → (L))
    {A : T → (L)} (ha : MDifferentiableAt IE IX A (a.c.symm y)) :
    F.alongField (a.c.symm y) (a.back y w) Y A =
      along (a.ambient (F.u (a.c.symm y))) Y (A ∘ a.c.symm) y w := by
  have he := mfderiv_comp y ha ((a.inv hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  exact congrArg (fun v : (L) => v - fderiv ℝ Y (F.ambientPoint (a.c.symm y)) (A (a.c.symm y)))
    (DFunLike.congr_fun he.symm w)

theorem bracketField_eq (hy : y ∈ a.c.target) (w : R) (Y H : (L) → (L))
    {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt IE IX (F.realPart (F.u (a.c.symm y)) Z) (a.c.symm y)) :
    F.bracketField Z (a.c.symm y) (a.back y w) Y H =
      projected (a.ambient (F.u (a.c.symm y)))
        (Jmatrix D (F.u (a.c.symm y)) (F.ambientPoint (a.c.symm y))) Y H
        (F.realPart (F.u (a.c.symm y)) Z ∘ a.c.symm)
        (F.imagPart (F.u (a.c.symm y)) Z ∘ a.c.symm) y w (ii • w) := by
  have hi := F.imagPart_diff Z hd
  unfold bracketField
  dsimp only
  rw [← a.back_I hy w,a.alongField_eq hy w Y hd,a.alongField_eq hy _ H hi,
    a.alongField_eq hy w Y hi,a.alongField_eq hy _ H hd]
  rfl

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
