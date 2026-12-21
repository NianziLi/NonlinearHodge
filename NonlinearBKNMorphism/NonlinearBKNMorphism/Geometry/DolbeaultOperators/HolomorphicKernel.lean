import NonlinearBKNMorphism.Geometry.ComplexBundles.HolomorphicFrames
import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault

/-!
# The Dolbeault kernel on holomorphic vertical sections

For a coefficient section on any open set, compute its components in an
ambient Hom frame and a local manifold chart. Complex differentiability of
these components follows from the analytic definition of holomorphic sections.
Hence the usual coordinate rule for a Dolbeault operator on all open sets
implies its vanishing on every holomorphic coefficient section.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.HolomorphicKernel

open CoverDolbeault SplittingCochains

universe u

variable {X : TopCat.{u}} {S E B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {ι A : Type*} {C : OpenCover X ι} {f : X → S}
  {W T : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  {G H : X → Type u} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]

/-- Charts, scalar components of the ambient Hom frame, and separating tests
for a coefficient-valued one-form. In finite-dimensional adapted coordinates,
matrix components are continuous complex-linear maps. -/
structure CoordinateTests (C : OpenCover X ι) (W T A : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T] (G : X → Type u)
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)] where
  chart : ι → OpenPartialHomeomorph X T
  source : ∀ i, (chart i).source = (C.U i : Set X)
  inverseHolomorphic : ∀ i (x : C.U i), MDifferentiableAt 𝓘(ℂ, T) 𝓘(ℂ, E)
    (chart i).symm (chart i x.val)
  component : ι → A → W →L[ℂ] ℂ
  test : (i : ι) → (x : C.U i) → A → T → G x.val →ₗ[ℂ] ℂ
  separatesZero : ∀ i (x : C.U i) (q : G x.val),
    (∀ a v, test i x a v q = 0) → q = 0

variable (J : CoordinateTests (E := E) C W T A G)
  (frames : HolomorphicFrames.Frames C (Ambient (E := E) (B := B) f) W)
  {M : Forms (Ambient (E := E) (B := B) f)} {Q : Forms G} {Z : Forms H}

/-- The scalar coefficient of a vertical section on the intersection of its
domain with a chart. Values outside this intersection are extended by zero
and are never differentiated there. -/
def coefficient (U : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) U)
    (i : ι) (a : A) (z : T) : ℂ := by
  classical
  let x := (J.chart i).symm z
  exact if h : x ∈ U ∧ x ∈ C.U i then
    J.component i a (frames.coord i ⟨x, h.2⟩
      ((toAmbient (E := E) (B := B) (f := f) U s.val) ⟨x,h.1⟩)) else 0

/-- A holomorphic section has genuinely complex-differentiable coefficients
in the inverse chart, even when the section is defined on a smaller open. -/
theorem differentiableAt_coefficient (U : Opens X)
    (s : Section (verticalForms (E := E) (B := B) (f := f) M) U)
    (hs : HolomorphicFrames.Regular (E := E) frames
      (toAmbient (E := E) (B := B) (f := f) U s.val))
    (i : ι) (x : U) (hi : x.val ∈ C.U i) (a : A) :
    DifferentiableAt ℂ (coefficient J frames U s i a) (J.chart i x.val) := by
  classical
  obtain ⟨g,hg,D,hxD,hDU,hDi,eq⟩ := hs x i hi
  have through : (J.chart i).symm (J.chart i x.val) = x.val :=
    (J.chart i).left_inv ((J.source i).symm ▸ hi)
  have invHol := J.inverseHolomorphic i ⟨x.val, hi⟩
  have hglobal : MDifferentiableAt 𝓘(ℂ, T) 𝓘(ℂ, ℂ)
      ((J.component i a) ∘ g ∘ (J.chart i).symm) (J.chart i x.val) := by
    apply (mdifferentiableAt_iff_differentiableAt.mpr (J.component i a).differentiableAt).comp
    apply MDifferentiableAt.comp _ _ invHol
    rw [through]
    exact hg
  have hD : ∀ᶠ z in 𝓝 (J.chart i x.val), (J.chart i).symm z ∈ D :=
    invHol.continuousAt (D.isOpen.mem_nhds (through.symm ▸ hxD))
  apply mdifferentiableAt_iff_differentiableAt.mp (hglobal.congr_of_eventuallyEq ?_)
  filter_upwards [hD] with z hz
  simp only [coefficient, Function.comp_apply]
  split
  next _ => exact congrArg (J.component i a) (eq ⟨_,hz⟩).symm
  next h => exact (h ⟨hDU hz, hDi hz⟩).elim

variable [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]

/-- The usual component formula for dbar, on each open in the site. -/
def CoordinateLaw
    (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q Z) : Prop :=
  ∀ (U : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) U)
    (i : ι) (x : U) (hi : x.val ∈ C.U i) (a : A) (v : T),
    J.test i ⟨x.val,hi⟩ a v ((D.d0 U s).val x) =
      LocalDolbeault.dbar (coefficient J frames U s i a) (J.chart i x.val) v

theorem killsHolomorphic_of_coordinateLaw
    (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q Z)
    (law : CoordinateLaw J frames D) :
    KillsHolomorphic D (HolomorphicFrames.asForms (E := E) frames) := by
  intro U s hs
  apply Subtype.ext
  funext x
  obtain ⟨i,hi⟩ := C.covers x.val
  apply J.separatesZero i ⟨x.val,hi⟩
  intro a v
  rw [law U s i x hi a v, LocalDolbeault.dbar_eq_zero_of_differentiableAt
    (differentiableAt_coefficient J frames U s hs i x hi a)]
  rfl

end NonlinearHodge.PaperGeometry.HolomorphicKernel
