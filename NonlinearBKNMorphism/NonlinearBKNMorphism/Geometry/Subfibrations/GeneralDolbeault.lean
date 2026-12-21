import NonlinearBKNMorphism.Geometry.Subfibrations.FamilyProjection

/-!
The adapted Dolbeault calculation over a source with an arbitrary
complex model. Only the local coordinate parameter uses the same
universe as the base. No replacement of the source manifold is needed.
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

open NonlinearHodge.PaperGeometry.LocalDolbeault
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

namespace FamilyChart
variable (a : FamilyChart F R) (C : ProductChart P G) {y : R}

abbrev fiber (y : R) : G := C.g (F.u (a.c.symm y))

abbrev domain : Set R := a.c.target ∩
  a.c.symm ⁻¹' (F.u ⁻¹' C.c.source)

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] [IsScalarTower ℝ ℂ G] in
theorem open_domain : IsOpen (a.domain C) :=
  a.c.isOpen_inter_preimage_symm (C.c.open_source.preimage F.smooth.continuous)

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] [IsScalarTower ℝ ℂ G] in
theorem smooth_fiber (hy : y ∈ a.domain C) : ContDiffAt ℝ ∞ (a.fiber C) y := by
  have h := (C.fiberAt hy.2).comp y ((F.smooth _).comp y (a.inv hy.1))
  exact contMDiffAt_iff_contDiffAt.mp h

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] [IsScalarTower ℝ ℂ G] in
theorem fiber_deriv (hy : y ∈ a.domain C) (v : R) :
    fderiv ℝ (a.fiber C) y v =
      fiberComponentD B V C.g (F.u (a.c.symm y)) (F.du _ (a.back y v)) := by
  have he := mfderiv_comp y ((C.fiberAt hy.2).mdifferentiableAt (by simp))
    (((F.smooth _).mdifferentiableAt (by simp)).comp y ((a.inv hy.1).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv,mfderiv_comp _ ((F.smooth _).mdifferentiableAt (by simp))
    ((a.inv hy.1).mdifferentiableAt (by simp))] at he
  exact DFunLike.congr_fun he v

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] [IsScalarTower ℝ ℂ G] in
theorem vertical_I (hy : y ∈ a.domain C) (v : R) (hv : a.p v = 0) :
    fderiv ℝ (a.fiber C) y (Complex.I • v) = Complex.I • fderiv ℝ (a.fiber C) y v := by
  have h := (a.vertical hy.1 v).mpr hv
  let u : verticalSpace B V P.f (F.u (a.c.symm y)) :=
    ⟨F.du _ (a.back y v),(F.project _ _).trans h⟩
  rw [a.fiber_deriv C hy,a.fiber_deriv C hy,a.back_I hy.1]
  have he : F.du (a.c.symm y) (Complex.I • a.back y v) = (P.J _ u).val :=
    (F.hol _ _ h).trans ((dolbeaultJ P D).vertical _ u)
  rw [he]
  exact C.cr _ hy.2 u

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ G] in
theorem matrix_injective (hy : y ∈ a.domain C) :
    Function.Injective (verticalMatrix a.p (a.fiber C) y) := by
  intro v w he
  change fderiv ℝ (a.fiber C) y v.val = fderiv ℝ (a.fiber C) y w.val at he
  rw [a.fiber_deriv C hy,a.fiber_deriv C hy] at he
  let r (b : (a.p).ker) : verticalSpace B V P.f (F.u (a.c.symm y)) :=
    ⟨F.du _ (a.back y b.val),(F.project _ _).trans ((a.vertical hy.1 b.val).mpr b.property)⟩
  have he' : r v = r w := C.fiber_injective hy.2 he
  exact Subtype.ext ((a.right hy.1).injective (F.injective _ (congrArg Subtype.val he')))

theorem frame_tangent (hy : y ∈ a.domain C) (z : P.T10 (F.u (a.c.symm y))) :
    z ∈ F.tangent10 (a.c.symm y) ↔ C.frame hy.2 z ∈ (verticalMatrix a.p (a.fiber C) y).range := by
  have h (v : (a.p).ker) : ∃ b : (F.π (a.c.symm y)).ker,
      b.val = a.back y v.val ∧
      C.frame hy.2 (F.vertical10 _ b) = verticalMatrix a.p (a.fiber C) y v := by
    let b : (F.π (a.c.symm y)).ker :=
      ⟨a.back y v.val,(a.vertical hy.1 v.val).mpr v.property⟩
    refine ⟨b,rfl,?_⟩
    rw [C.frame_read]
    exact (C.coordinate_graph hy.2 ⟨F.du _ b.val,(F.project _ _).trans b.property⟩).trans
      (a.fiber_deriv C hy v.val).symm
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨v,hv⟩ := (a.left hy.1).surjective b.val
    have h0 : a.p v = 0 := (a.vertical hy.1 v).mp (by rw [hv]; exact b.property)
    obtain ⟨b',hb',he⟩ := h ⟨v,h0⟩
    have he' : b' = b := Subtype.ext (hb'.trans hv)
    exact ⟨⟨v,h0⟩,by rw [he'] at he; exact he.symm⟩
  · rintro ⟨v,hv⟩
    obtain ⟨b,_,he⟩ := h v
    exact ⟨b,(C.frame hy.2).injective (he.trans hv)⟩

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ R] [IsScalarTower ℝ ℂ G] in
theorem pseudo (hu : ∀ x v, F.du x (Complex.I • v) = (dolbeaultJ P D).J (F.u x) (F.du x v))
    (hy : y ∈ a.domain C) (w : R) :
    delta false (a.fiber C) y w = Relative.gamma D C a.s (a.p w) ((a.p y),a.fiber C y) := by
  have h := a.maps _ (a.c.map_target hy.1)
  have he : bundleD (B := B) (V := V) P.f (F.u (a.c.symm y)) (F.du _ (a.back y w)) =
      Linearization.baseD (chartAt B a.s).symm (chartAt B a.s (P.f (F.u (a.c.symm y)))) (a.p w) := by
    rw [F.project,a.project hy.1,a.base hy.1]
  have hg := Relative.gamma_apply D C a.s hy.2 h (a.p w) _ he
  rw [a.base hy.1] at hg
  unfold delta
  rw [a.fiber_deriv C hy,a.fiber_deriv C hy,a.back_I hy.1,hu]
  exact hg.symm

/-- Coordinate representative of a section of the pulled-back bundle. -/
def readSection (Z : ∀ t, P.T10 (F.u t)) (y : R) : G :=
  readCoord (fiberComponentD B V C.g (F.u (a.c.symm y))) (Z (a.c.symm y)).val

/-- Dolbeault derivative in this adapted chart, transported back into
the given vertical (1,0) tangent space. -/
def dbar (hy : y ∈ a.domain C) (Z : ∀ t, P.T10 (F.u t)) (w : R) :
    P.T10 (F.u (a.c.symm y)) :=
  (C.frame hy.2).symm (verticalDbar a.p (Relative.gamma D C a.s (a.p w))
    (a.fiber C) (a.readSection C Z) y w)

/-- Invariance, expressed in terms of differentiable local sections
with values in the original subspace near the point. -/
def Preserves (hy : y ∈ a.domain C) : Prop :=
  ∀ Z : (t : T) → P.T10 (F.u t), DifferentiableAt ℝ (a.readSection C Z) y →
    (∀ᶠ t in 𝓝 (a.c.symm y), Z t ∈ F.tangent10 t) →
    ∀ w, a.dbar C hy Z w ∈ F.tangent10 (a.c.symm y)

/-- Pseudo-holomorphicity suffices for invariance, in every adapted chart. -/
theorem preserves [FiniteDimensional ℝ R] [FiniteDimensional ℝ G]
    (hu : ∀ x v, F.du x (Complex.I • v) = (dolbeaultJ P D).J (F.u x) (F.du x v))
    (hy : y ∈ a.domain C) : a.Preserves C hy := by
  intro Z hd hZ w
  rw [a.frame_tangent C hy,dbar,LinearEquiv.apply_symm_apply]
  have hg := Relative.gamma_smooth D C a.s hy.2 (a.maps _ (a.c.map_target hy.1)) (a.p w)
  rw [a.base hy.1] at hg
  have hnear := (a.open_domain C).eventually_mem hy
  apply relativeSection_dbar ((a.smooth_fiber C hy).of_le (by simp))
    (hg.differentiableAt (by simp))
    (hnear.mono fun _ h => a.vertical_I C h) (a.matrix_injective C hy)
    (hnear.mono fun _ h => a.pseudo C hu h w) hd
  filter_upwards [hnear,(a.inv hy.1).continuousAt.eventually hZ] with z hz h
  exact (a.frame_tangent C hz _).mp h

end FamilyChart

/- The invariance tests cover the entire family as soon as adapted
product charts cover its image. Only the target charts are input. -/
local notation "K₀" => RankModel ℂ (Module.finrank ℂ E - Module.finrank ℂ B)

theorem general_dbar_stability [FiniteDimensional ℂ E] [FiniteDimensional ℝ G]
    [IsManifold 𝓘(ℂ,E) 1 T]
    (hu : ∀ x v, F.du x (Complex.I • v) = (dolbeaultJ P D).J (F.u x) (F.du x v))
    (cover : ∀ x, ∃ C : ProductChart P G, F.u x ∈ C.c.source) :
    ∀ x, ∃ (a : F.FamilyChart (B × K₀)) (C : ProductChart P G) (y : B × K₀),
      a.c.symm y = x ∧ ∃ hy : y ∈ a.domain C, a.Preserves C hy := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  intro x
  obtain ⟨a,ha⟩ := F.family_chart x
  obtain ⟨C,hC⟩ := cover x
  have h : a.c x ∈ a.domain C :=
    ⟨a.c.map_source ha,show F.u (a.c.symm (a.c x)) ∈ C.c.source by rwa [a.c.left_inv ha]⟩
  exact ⟨a,C,a.c x,a.c.left_inv ha,h,a.preserves C hu h⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
