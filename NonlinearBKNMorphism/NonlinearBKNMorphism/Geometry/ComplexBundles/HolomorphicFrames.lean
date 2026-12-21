import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.SplittingCochains
import NonlinearBKNMorphism.Cohomology.Sheaves.TangentSheaves

/-!
# Holomorphic sections in bundle frames

A section is tested in each chosen complex-linear frame at every point of its
domain. Its coefficient function must have a germ which is complex manifold
differentiable at that point. The use of a germ avoids selecting an extension
outside the chart. If the frames belong to a holomorphic bundle atlas, these
are precisely its holomorphic sections.

For the Hom bundle of the tangent sequence, a bundle map which in adapted
frames is a fixed continuous complex-linear map preserves this predicate.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.HolomorphicFrames

universe u

variable {X : TopCat.{u}} {ι : Type*} {F G : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {C : CoverDolbeault.OpenCover X ι}

/-- Fiber coordinates supplied on the opens of a bundle atlas. -/
structure Frames (C : CoverDolbeault.OpenCover X ι) (F : X → Type u)
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  coord (i : ι) (x : C.U i) : F x.val ≃ₗ[ℂ] V

variable (A : Frames C F V)

/-- On each frame domain the germ of the section coefficients is
complex differentiable at every point of the overlap with the section domain. -/
def Regular {U : Opens X} (s : (x : U) → F x.val) : Prop :=
  ∀ (x : U) (i : ι), x.val ∈ C.U i →
    ∃ (g : X → V), MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, V) g x.val ∧
      ∃ (D : Opens X) (_ : x.val ∈ D) (hU : D ≤ U) (hi : D ≤ C.U i),
        ∀ y : D, g y.val = A.coord i ⟨y.val, hi y.property⟩ (s ⟨y.val, hU y.property⟩)

theorem regular_restrict {U U' : Opens X} (h : U' ≤ U) (s : (x : U) → F x.val)
    (hs : Regular (E := E) A s) :
    Regular (E := E) A (fun x : U' => s ⟨x.val, h x.property⟩) := by
  intro x i hx
  obtain ⟨g, hg, D, hxD, hU, hi, eq⟩ := hs ⟨x.val, h x.property⟩ i hx
  refine ⟨g, hg, D ⊓ U', ⟨hxD, x.property⟩, inf_le_right, inf_le_left.trans hi, ?_⟩
  intro y
  exact eq ⟨y.val, y.property.1⟩

theorem regular_add {U : Opens X} {a b : (x : U) → F x.val}
    (ha : Regular (E := E) A a) (hb : Regular (E := E) A b) :
    Regular (E := E) A (a + b) := by
  intro x i hx
  obtain ⟨g, hg, D, hxD, hDU, hDi, eqg⟩ := ha x i hx
  obtain ⟨k, hk, D', hxD', hD'U, hD'i, eqk⟩ := hb x i hx
  refine ⟨g + k, hg.add hk, D ⊓ D', ⟨hxD, hxD'⟩, inf_le_left.trans hDU,
    inf_le_left.trans hDi, ?_⟩
  intro y
  simp only [Pi.add_apply, map_add]
  rw [eqg ⟨y.val, y.property.1⟩, eqk ⟨y.val, y.property.2⟩]

theorem regular_neg {U : Opens X} {a : (x : U) → F x.val}
    (ha : Regular (E := E) A a) : Regular (E := E) A (-a) := by
  intro x i hx
  obtain ⟨g, hg, D, hxD, hU, hi, eq⟩ := ha x i hx
  refine ⟨-g, hg.neg, D, hxD, hU, hi, ?_⟩
  intro y
  simp only [Pi.neg_apply, map_neg, eq y]

/-- A section with constant coefficients in each chart is holomorphic.
For the End bundle this applies to the section of identity maps. -/
theorem regular_of_constant_coordinates {U : Opens X} (s : (x : U) → F x.val)
    (v : ι → V) (const : ∀ (x : U) (i : ι) (h : x.val ∈ C.U i),
      A.coord i ⟨x.val, h⟩ (s x) = v i) : Regular (E := E) A s := by
  intro x i hx
  refine ⟨fun _ => v i, mdifferentiableAt_const, U ⊓ C.U i, ⟨x.property, hx⟩,
    inf_le_left, inf_le_right, ?_⟩
  intro y
  exact (const ⟨y.val, y.property.1⟩ i y.property.2).symm

/-- A chartwise constant linear bundle map takes holomorphic sections to
holomorphic sections. In particular this applies to postcomposition by the
tangent projection in adapted frames. -/
theorem map_regular (B : Frames C G W) (P : (x : X) → F x →ₗ[ℂ] G x)
    (T : ι → V →L[ℂ] W) (commute : ∀ i (x : C.U i) (v : F x.val),
      B.coord i x (P x.val v) = T i (A.coord i x v))
    {U : Opens X} {s : (x : U) → F x.val} (hs : Regular (E := E) A s) :
    Regular (E := E) B (fun x : U => P x.val (s x)) := by
  intro x i hx
  obtain ⟨g, hg, D, hxD, hU, hi, eq⟩ := hs x i hx
  refine ⟨(T i) ∘ g, ?_, D, hxD, hU, hi, ?_⟩
  · exact (mdifferentiableAt_iff_differentiableAt.mpr (T i).differentiableAt).comp x.val hg
  · intro y
    simp only [Function.comp_apply, eq y, commute]

/-- These are actual additive local predicates for the section sheaves of
the tangent-sequence construction. -/
def regularSections : TangentSheaves.RegularSections F where
  pred := Regular (E := E) A
  res i s hs := regular_restrict A i.le s hs
  locality := by
    intro U s h x i hx
    obtain ⟨V', hxV, incl, hV⟩ := h x
    obtain ⟨g, hg, D, hxD, hD, hi, eq⟩ := hV ⟨x.val, hxV⟩ i hx
    exact ⟨g, hg, D, hxD, hD.trans incl.le, hi, eq⟩
  zero_mem U := regular_of_constant_coordinates A (0 : (x : U) → F x.val) (fun _ => 0)
    (fun x i h => by simp)
  add_mem := regular_add A
  neg_mem := regular_neg A

/-- The coordinate map on Hom sends a fiberwise map to its matrix between
the given source and target frames. A finite-dimensional source turns that
matrix into a continuous linear operator. -/
def homFrames (source : Frames C G W) (target : Frames C F V) [FiniteDimensional ℂ W] :
    Frames C (TangentSheaves.Middle F G) (W →L[ℂ] V) where
  coord i x := ((source.coord i x).arrowCongr (target.coord i x)).trans
    LinearMap.toContinuousLinearMap

@[simp] theorem homFrames_apply (source : Frames C G W) (target : Frames C F V)
    [FiniteDimensional ℂ W] (i : ι) (x : C.U i) (L : G x.val →ₗ[ℂ] F x.val) (w : W) :
    (homFrames source target).coord i x L w =
      target.coord i x (L ((source.coord i x).symm w)) := rfl

/-- The Hom sequence of a map which is constant in adapted frames,
with identity and projection holomorphicity proved in the matrix frames. -/
def holomorphicSequence (tangent : Frames C F V) (base : Frames C G W)
    [FiniteDimensional ℂ W] (p : (x : X) → F x →ₗ[ℂ] G x)
    (coordProjection : ι → V →L[ℂ] W)
    (adapted : ∀ i (x : C.U i) v,
      base.coord i x (p x.val v) = coordProjection i (tangent.coord i x v)) :
    TangentSheaves.HolomorphicSequence p where
  ambient := regularSections (E := E) (homFrames base tangent)
  base := regularSections (E := E) (homFrames base base)
  projection_regular := by
    intro U s hs
    let P (x : X) : TangentSheaves.Middle F G x →ₗ[ℂ] TangentSheaves.Middle G G x :=
      (LinearMap.llcomp ℂ (G x) (F x) (G x)) (p x)
    apply map_regular (E := E) (homFrames base tangent) (homFrames base base) P
      (fun i => (ContinuousLinearMap.compL ℂ W V W) (coordProjection i)) _ hs
    intro i x L
    ext w
    exact adapted i x (L ((base.coord i x).symm w))
  identity_regular := by
    change Regular (E := E) (homFrames base base) (U := ⊤) (fun _ => LinearMap.id)
    apply regular_of_constant_coordinates (E := E) (U := ⊤) (homFrames base base) (fun _ => LinearMap.id) (fun _ => ContinuousLinearMap.id ℂ W)
    intro x i hx
    ext w
    exact (base.coord i ⟨x.val, hx⟩).apply_symm_apply w

section Composition
variable {H : X → Type u} [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Composition of holomorphic Hom sections is holomorphic in the induced
frames, by the differentiability of composition of continuous linear maps. -/
theorem regular_comp (A : Frames C F V) (B : Frames C G W) (D : Frames C H Z)
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z] {U : Opens X}
    {a : (x : U) → G x.val →ₗ[ℂ] F x.val} {b : (x : U) → H x.val →ₗ[ℂ] G x.val}
    (ha : Regular (E := E) (homFrames B A) a) (hb : Regular (E := E) (homFrames D B) b) :
    Regular (E := E) (homFrames D A) (fun x : U => (a x).comp (b x)) := by
  intro x i hx
  obtain ⟨g, hg, U₁, hx₁, h₁U, h₁i, eqg⟩ := ha x i hx
  obtain ⟨k, hk, U₂, hx₂, h₂U, h₂i, eqk⟩ := hb x i hx
  refine ⟨fun y => (g y).comp (k y), ?_, U₁ ⊓ U₂, ⟨hx₁, hx₂⟩,
    inf_le_left.trans h₁U, inf_le_left.trans h₁i, ?_⟩
  · have pair := (mdifferentiableAt_prod_module_iff (fun y => (g y, k y))).2 ⟨hg, hk⟩
    have hc : DifferentiableAt ℂ (fun z : (W →L[ℂ] V) × (Z →L[ℂ] W) => z.1.comp z.2)
        (g x.val, k x.val) := differentiableAt_fst.clm_comp differentiableAt_snd
    exact (mdifferentiableAt_iff_differentiableAt.mpr hc).comp x.val pair
  · intro y
    have hgy := eqg ⟨y.val, y.property.1⟩
    have hky := eqk ⟨y.val, y.property.2⟩
    dsimp only at hgy hky ⊢
    rw [hgy, hky]
    ext z
    simp only [ContinuousLinearMap.comp_apply, homFrames_apply, LinearMap.comp_apply,
      LinearEquiv.symm_apply_apply]

end Composition

/-- The same analytic predicate as a complex submodule on each open, for
the regularity of the Čech cochains. -/
def asForms : CoverDolbeault.Forms F where
  regular U := {
    carrier := {s | Regular (E := E) A (U := U) s}
    zero_mem' := (regularSections (E := E) A).zero_mem U
    add_mem' := regular_add A
    smul_mem' := by
      intro c s hs x i hx
      obtain ⟨g, hg, D, hxD, hU, hi, eq⟩ := hs x i hx
      refine ⟨c • g, hg.const_smul c, D, hxD, hU, hi, ?_⟩
      intro y
      simp only [Pi.smul_apply, map_smul, eq y] }
  restrict_mem h s hs := regular_restrict A h s hs

/-- A constant vector in chart i gives a section over that chart. -/
def frameSection (i : ι) (v : V) (x : C.U i) : F x.val :=
  (A.coord i x).symm v

/-- On every overlap, the change-of-frame matrix applied to each constant
vector has holomorphic coordinate germs. For finite-dimensional V this tests
the columns of its transition matrices. -/
def HolomorphicTransitions : Prop :=
  ∀ i v, Regular (E := E) A (frameSection A i v)

section Tangent

variable {M B : Type u} [NormedAddCommGroup M] [NormedSpace ℂ M] [ChartedSpace M X]
  [NormedAddCommGroup B] [NormedSpace ℂ B] {S : Type u} [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {V₀ : Type u} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]

/-- Differentiate an adapted holomorphic chart and express its base component
in the chosen pullback-base frame. -/
def adaptedTangentFrames (a : TangentSequence.AdaptedAtlas (E := M) (B := B) f V₀ ι)
    (base : Frames (SplittingCochains.atlasCover a) (fun x => TangentSpace 𝓘(ℂ, B) (f x)) W) :
    Frames (SplittingCochains.atlasCover a) (fun x => TangentSpace 𝓘(ℂ, M) x) (V₀ × W) where
  coord i x := ((a.atChart i).tangentFrame x.property).toLinearEquiv.trans
    ((LinearEquiv.refl ℂ V₀).prodCongr (base.coord i x))

/-- For the tangent projection the constant coordinate linear map is the
second projection. The sequence and its sheaves are constructed from the
actual complex derivative df. The base frames are local frames of f*TS,
chosen on the same (possibly refined) atlas. -/
def adaptedTangentSequence (a : TangentSequence.AdaptedAtlas (E := M) (B := B) f V₀ ι)
    (base : Frames (SplittingCochains.atlasCover a) (fun x => TangentSpace 𝓘(ℂ, B) (f x)) W)
    [FiniteDimensional ℂ W] :
    TangentSheaves.HolomorphicSequence (TangentSequence.projection (E := M) (B := B) f) := by
  apply holomorphicSequence (E := M) (adaptedTangentFrames a base) base _
    (fun _ => ContinuousLinearMap.snd ℂ V₀ W)
  intro i x v
  exact congrArg (base.coord i x) ((a.atChart i).tangentFrame_snd x.property v).symm

/-- The derivative of the inverse chart has constant column (0,id) in
its own Hom frame. This is a calculation with the actual standard splitting. -/
theorem sigma_in_own_frame (a : TangentSequence.AdaptedAtlas (E := M) (B := B) f V₀ ι)
    (base : Frames (SplittingCochains.atlasCover a) (fun x => TangentSpace 𝓘(ℂ, B) (f x)) W)
    [FiniteDimensional ℂ W] (i : ι) (x : (SplittingCochains.atlasCover a).U i) :
    (homFrames base (adaptedTangentFrames a base)).coord i x (a.sigma i x.val x.property).val =
      ContinuousLinearMap.inr ℂ V₀ W := by
  apply ContinuousLinearMap.ext
  intro w
  let v := (base.coord i x).symm w
  have h : (a.atChart i).tangentFrame x.property ((a.sigma i x.val x.property).val v) = (0, v) :=
    (a.atChart i).sigma_coordinates x.property v
  change ((LinearEquiv.refl ℂ V₀).prodCongr (base.coord i x))
    ((a.atChart i).tangentFrame x.property ((a.sigma i x.val x.property).val v)) = (0, w)
  rw [h]
  exact Prod.ext rfl ((base.coord i x).apply_symm_apply w)

/-- The standard holomorphic local splittings of df as regular Čech sections.
Their holomorphy follows from the bundle atlas' holomorphic transitions. -/
def standardLocalSplittings (a : TangentSequence.AdaptedAtlas (E := M) (B := B) f V₀ ι)
    (base : Frames (SplittingCochains.atlasCover a) (fun x => TangentSpace 𝓘(ℂ, B) (f x)) W)
    [FiniteDimensional ℂ W]
    (transitions : HolomorphicTransitions (E := M) (homFrames base (adaptedTangentFrames a base))) :
    SplittingCochains.LocalSplittings (E := M) (B := B) (f := f) (SplittingCochains.atlasCover a)
      (asForms (E := M) (homFrames base (adaptedTangentFrames a base))) := by
  apply SplittingCochains.atlasSplittings a
  intro i
  let frames := homFrames base (adaptedTangentFrames a base)
  have eq : (fun x : (SplittingCochains.atlasCover a).U i => (a.sigma i x.val x.property).val) =
      frameSection frames i (ContinuousLinearMap.inr ℂ V₀ W) := by
    funext x
    exact (frames.coord i x).eq_symm_apply.mpr (sigma_in_own_frame a base i x)
  rw [eq]
  exact transitions i (ContinuousLinearMap.inr ℂ V₀ W)

end Tangent

end NonlinearHodge.PaperGeometry.HolomorphicFrames
