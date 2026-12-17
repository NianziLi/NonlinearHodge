import ComplexFiberBundle.Geometry.DolbeaultOperators.CanonicalDbar

/-! # The short local-image complex of the geometric Dolbeault operator

Its degree-one sections are locally derivatives of smooth vertical Hom
sections. The zero term in degree two truncates this image complex. -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

local notation "P" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
local notation "Ω" => TangentForms.Omega01 (E := E) (B := B) f
local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "W" => (B →L[ℂ] B × V)

variable (hinv : k.InverseHolomorphic)

/-- A coefficient-valued one-form that has a smooth primitive near each point. -/
def InDbarImage (O : Opens X) (r : Raw Ω O) : Prop :=
  ∀ x : O, ∃ (J : Opens X) (_ : x.val ∈ J) (j : J ≤ O) (t : Section P J),
    (k.canonicalDbar hinv J t).val = restrictFn j r

theorem inDbarImage_dbar (O : Opens X) (t : Section P O) :
    k.InDbarImage hinv O (k.canonicalDbar hinv O t).val :=
  fun x => ⟨O, x.property, le_rfl, t, rfl⟩

theorem inDbarImage_smooth {O : Opens X} {r : Raw Ω O} (h : k.InDbarImage hinv O r) :
    r ∈ k.smoothOneForms.regular O := by
  apply k.smoothOne_local
  intro x
  obtain ⟨J, hx, j, t, ht⟩ := h x
  exact ⟨J, hx, j, ht ▸ (k.canonicalDbar hinv J t).property⟩

/-- The local image as a subspace of the actual coefficient-valued
one-forms on every open subset. -/
def localImageForms : Forms Ω where
  regular O := {
    carrier := {r | k.InDbarImage hinv O r}
    zero_mem' := by simpa using k.inDbarImage_dbar hinv O 0
    add_mem' := by
      intro r s hr hs x
      obtain ⟨J, hxJ, j, t, ht⟩ := hr x
      obtain ⟨K, hxK, l, u, hu⟩ := hs x
      let W' := J ⊓ K
      let a : W' ≤ J := inf_le_left
      let b : W' ≤ K := inf_le_right
      refine ⟨W', ⟨hxJ,hxK⟩, a.trans j, restrict P a t + restrict P b u, ?_⟩
      rw [map_add, ← k.canonicalDbar_restrict, ← k.canonicalDbar_restrict]
      exact congrArg₂ HAdd.hAdd (congrArg (restrictFn a) ht) (congrArg (restrictFn b) hu)
    smul_mem' := by
      intro c r hr x
      obtain ⟨J,hx,j,t,ht⟩ := hr x
      refine ⟨J,hx,j,c • t, ?_⟩
      rw [map_smul]
      exact congrArg (c • ·) ht }
  restrict_mem {O J} j r hr x := by
    obtain ⟨K,hx,l,t,ht⟩ := hr ⟨x.val,j x.property⟩
    let W' := O ⊓ K
    let a : W' ≤ O := inf_le_left
    let b : W' ≤ K := inf_le_right
    refine ⟨W', ⟨x.property,hx⟩, a, restrict P b t, ?_⟩
    rw [← k.canonicalDbar_restrict]
    exact congrArg (restrictFn b) ht

theorem localImage_local : AnalyticResolution.Local (X := TopCat.of X) (k.localImageForms hinv) := by
  intro O r hr x
  obtain ⟨J,hx,j,hJ⟩ := hr x
  obtain ⟨K,hxK,l,t,ht⟩ := hJ ⟨x.val,hx⟩
  exact ⟨K,hxK,l.trans j,t,ht⟩

/-- Zero two-forms, the terminal term of the truncated image sequence. -/
def zeroTwoForms : Forms (TangentForms.Omega02 (E := E) (B := B) f) where
  regular _ := ⊥
  restrict_mem j s hs := by
    have eq : s = 0 := (Submodule.mem_bot ℂ).mp hs
    rw [eq]
    exact (⊥ : Submodule ℂ _).zero_mem

def imageDbarData : DolbeaultData P (k.localImageForms hinv) (zeroTwoForms (E := E) (B := B) (f := f)) where
  d0 O := {
    toFun := fun s => ⟨(k.canonicalDbar hinv O s).val, k.inDbarImage_dbar hinv O s⟩
    map_add' s t := Subtype.ext
      (congrArg (fun r : Section k.smoothOneForms O => r.val) ((k.canonicalDbar hinv O).map_add s t))
    map_smul' c s := Subtype.ext
      (congrArg (fun r : Section k.smoothOneForms O => r.val) ((k.canonicalDbar hinv O).map_smul c s)) }
  d1 _ := 0
  restrict_d0 j s := Subtype.ext (congrArg (fun r => r.val) (k.canonicalDbar_restrict hinv j s))
  restrict_d1 _ _ := rfl
  square_zero _ _ := rfl

/-- Tangent-sequence presentation using the short local-image complex.
No full degree-one differential is required. -/
def imageCalculus : Calculus k where
  smoothHom := k.smoothHomForms
  oneForms := k.localImageForms hinv
  twoForms := zeroTwoForms
  dbar := k.imageDbarData hinv
  holSmooth := k.holomorphicHom_le_smoothHom hinv
  transitions := k.homFrameTransitions hinv
  inverseHol := hinv
  coordinateLaw := k.canonicalDbar_coordinate hinv
  smoothCoefficients := k.smoothHom_chartCoefficients hinv
  localOne := by
    intro r hr
    apply k.localImage_local hinv
    intro x
    obtain ⟨i,hi⟩ := U.covers x.val
    exact ⟨U.U i,hi,le_top,hr i⟩

def imageCalculusAnalysis : (k.imageCalculus hinv).ImageAnalysis :=
  k.smoothHom_imageAnalysis (k.imageCalculus hinv) rfl (k.localImage_local hinv)

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- Theorem 3.5: the tangent extension equals the class of the independently
computed curvature, for a biholomorphic adapted atlas and pure connection. -/
theorem theorem_3_5_canonical_image (nabla : (k.imageCalculus hinv).PureConnection) :
    (k.imageCalculus hinv).extensionClass =
      (k.imageCalculus hinv).curvatureClassViaImage (k.imageCalculusAnalysis hinv) nabla :=
  (k.imageCalculus hinv).theorem_3_5_image _ nabla

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
