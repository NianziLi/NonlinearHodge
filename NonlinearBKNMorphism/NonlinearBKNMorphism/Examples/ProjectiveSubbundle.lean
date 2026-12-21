import NonlinearBKNMorphism.Examples.Projective538Measure
import NonlinearBKNMorphism.Examples.ProjectiveRadial
import NonlinearBKNMorphism.Examples.ProjectiveAffineVelocity
import NonlinearBKNMorphism.Geometry.Subfibrations.CanonicalDegree

/-!
# The transgressed degree from local projective coordinates

An affine chart on each level set extends in an adapted unitary frame
on the total space. A single pullback formula for the ambient dual
tautological curvature gives the vertical Fubini–Study volume and
the induced horizontal curvature on the projectivized subbundle.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance projectivizedSource : IsManifold 𝓘(ℝ,B × (Affine.Model k)) ∞ T := Graphs.realBaseSmooth (B × (Affine.Model k)) T
local instance projectivizedBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectivizedBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (ha : FiberAdapted θ θbar m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × (Affine.Model k)) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)


open Subbundles Subbundles.Projective537 Affine
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable [MeasurableSpace T]
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [MeasurableSpace (ℙ ℂ G)]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {q : ∀ s, F.Fiber s ≃ᵐ ℙ ℂ G}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "n₀" => Module.finrank ℂ B
local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "J₀" => F.fiberInclusion
local notation "A₁" s => induced (K s) (j s)

/-- Projective coordinates on one fiber, extended to a smooth affine
coordinate near the fiber in the source. -/
structure AffinePatch {s : S} (K : Gauge B E) (j : G →ₗᵢ[ℂ] E)
    (q : F.Fiber s ≃ᵐ ℙ ℂ G) (Ω : Subfibrations.TwoForm (B × V) X) where
  c : OpenPartialHomeomorph (F.Fiber s) (Affine.Model k)
  frame : Affine.Ambient k ≃ₗᵢ[ℂ] G
  full : c.target = Set.univ
  forward : ContMDiffOn 𝓘(ℝ,W₀) 𝓘(ℝ,W₀) ∞ c c.source
  inverse : ContMDiffOn 𝓘(ℝ,W₀) 𝓘(ℝ,W₀) ∞ c.symm c.target
  complex : ∀ z u, D W₀ W₀ c.symm z (Complex.I • u) = Complex.I • D W₀ W₀ c.symm z u
  read : ∀ z, q (c.symm z) = Affine.point frame z
  t : T → Affine.Model k
  smooth : ∀ z, ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,W₀) ∞ t (F.fiberInclusion s (c.symm z))
  restrict : ∀ z, t (F.fiberInclusion s (c.symm z)) = z
  curvature : ∀ z u v,
    let x := F.fiberInclusion s (c.symm z)
    let V (w : D₀) := (F.π x w,frame (direction (D D₀ W₀ t x w)))
    F.pullForm Ω x u v = chernForm ((-1 : ℝ) • coefficient K)
      (0,j (frame (representative z))) (includeRep j (V u)) (includeRep j (V v))

variable {s : S} (C : AffinePatch (K s) (j s) (q s) Ω)

namespace AffinePatch

def velocity (z : W₀) (u : W₀) : D₀ :=
  D W₀ D₀ (J₀ s) (C.c.symm z) (D W₀ W₀ C.c.symm z u)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem vertical (z u : W₀) :
    F.π (J₀ s (C.c.symm z)) (C.velocity z u) = 0 :=
  F.fiber_vertical s _ _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem recovers (z u : W₀) :
    D D₀ W₀ C.t (J₀ s (C.c.symm z)) (C.velocity z u) = u := by
  have hz : z ∈ C.c.target := C.full ▸ Set.mem_univ z
  have hc := (C.inverse.contMDiffAt (C.c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hj := ((F.fiber_smooth s) (C.c.symm z)).mdifferentiableAt (by simp)
  have he : C.t ∘ J₀ s ∘ C.c.symm = id := funext C.restrict
  have hd := mfderiv_comp z ((C.smooth z).mdifferentiableAt (by simp)) (hj.comp z hc)
  rw [he,mfderiv_id,mfderiv_comp z hj hc] at hd
  exact (DFunLike.congr_fun hd u).symm

theorem corrected (hd : DifferentiableAt ℝ (K s) 0) (z : W₀) (u v : D₀) :
    let x := J₀ s (C.c.symm z)
    let V (w : D₀) := correctedVelocity C.frame (A₁ s) 0 z (F.π x w) (D D₀ W₀ C.t x w)
    F.pullForm Ω x u v = chernForm ((-1 : ℝ) • coefficient (A₁ s))
      (0,C.frame (representative z)) (V u) (V v) := by
  dsimp only
  rw [C.curvature]
  dsimp only
  rw [inclusion_pullback (K s) (j s) hd (frame_ne_zero C.frame z),
    correctedVelocity, correctedVelocity,
    chern_radial (A₁ s) (induced_differentiable _ _ hd) (frame_ne_zero C.frame z)]

theorem fiber_curvature (hd : DifferentiableAt ℝ (K s) 0) (z u v : W₀) :
    val ((Z₀) s).omega (C.c.symm z)
      ![D W₀ W₀ C.c.symm z u, Complex.I • D W₀ W₀ C.c.symm z v] =
      chernForm ((-1 : ℝ) • coefficient (A₁ s)) (0,C.frame (representative z))
        (0,C.frame (tangent z u)) (0,Complex.I • C.frame (tangent z v)) := by
  rw [← C.complex,FiberSlice.omega,val_pull]
  change F.pullForm Ω (J₀ s (C.c.symm z)) (C.velocity z u) (C.velocity z (Complex.I • v)) = _
  rw [C.corrected hd]
  dsimp only
  rw [C.vertical,C.vertical,C.recovers,C.recovers,corrected_vertical,corrected_vertical,
    tangent_smul,map_smul]

variable (L : F.OrthogonalLift Ω)

theorem lifts (hd : DifferentiableAt ℝ (K s) 0) (hu : unitaryAt (K s) 0) (z : W₀) (a : B) :
    let x := J₀ s (C.c.symm z)
    correctedVelocity C.frame (A₁ s) 0 z (F.π x (L.lift x a)) (D D₀ W₀ C.t x (L.lift x a)) =
      lift (A₁ s) 0 (C.frame (representative z)) a := by
  let x := J₀ s (C.c.symm z)
  dsimp only
  rw [L.right]
  apply corrected_horizontal _ _ (induced_differentiable _ _ hd) (unitary_induced _ _ hu)
  intro v
  have h := L.orth x a (C.velocity z v) (C.vertical z v)
  rw [C.corrected hd] at h
  dsimp only at h
  rw [L.right,C.vertical,C.recovers] at h
  exact h

theorem horizontal_value (hd : DifferentiableAt ℝ (K s) 0) (hu : unitaryAt (K s) 0)
    (z : W₀) (a b : B) :
    L.block 0 (J₀ s (C.c.symm z)) a b = lineForm (A₁ s) 0 a b (q s (C.c.symm z)) := by
  rw [OrthogonalLift.block_apply,C.corrected hd]
  dsimp only
  rw [C.lifts L hd hu,C.lifts L hd hu,C.read]
  exact (sub_zero _).trans
    (Affine.horizontal_value C.frame (A₁ s) (induced_differentiable _ _ hd) z a b)

end AffinePatch

/-- A local affine description at every point of the family. -/
structure AffineAtlas (K : S → Gauge B E) (j : S → G →ₗᵢ[ℂ] E)
    (q : ∀ s, F.Fiber s ≃ᵐ ℙ ℂ G) (Ω : Subfibrations.TwoForm (B × V) X) where
  diff : ∀ s, DifferentiableAt ℝ (K s) 0
  unitary : ∀ s, unitaryAt (K s) 0
  patch : ∀ s, F.Fiber s → AffinePatch (K s) (j s) (q s) Ω
  mem : ∀ s y, y ∈ (patch s y).c.source

namespace AffineAtlas

variable (A : AffineAtlas K j q Ω) (L : F.OrthogonalLift Ω)

include A

theorem horizontal (s : S) (y : F.Fiber s) (a b : B) :
    L.block 0 (J₀ s y) a b = lineForm (A₁ s) 0 a b (q s y) := by
  let C := A.patch s y
  have h := C.horizontal_value L (A.diff s) (A.unitary s) (C.c y) a b
  rwa [C.c.left_inv (A.mem s y)] at h

variable [BorelSpace T] [SecondCountableTopology T] [BorelSpace (ℙ ℂ G)]

local instance projectivizedFiber (s : S) : IsManifold 𝓘(ℝ,Affine.Model k) ∞ (F.Fiber s) :=
  Graphs.realBaseSmooth _ _

theorem fiber_volume (s : S) (e : Affine.Ambient k ≃ₗᵢ[ℂ] G) :
    ((Z₀) s).measure.map (q s) = fsVolume e := by
  have hd := induced_differentiable (K s) (j s) (A.diff s)
  rw [← curvatureVolume_eq e (A₁ s) hd]
  apply chart_volume ((Z₀) s).positive _ _ hd
  intro y
  let C := A.patch s y
  exact ⟨C.c,C.frame,A.mem s y,C.full,C.forward,C.inverse,C.read,
    C.fiber_curvature ind hΩ (A.diff s)⟩

theorem volume_one (s : S) : ((Z₀) s).volume = 1 := by
  let e := (A.patch s (Classical.arbitrary (F.Fiber s))).frame
  have hm := A.fiber_volume ind hΩ s e
  have hu := congrArg (fun μ : Measure (ℙ ℂ G) => μ Set.univ) hm
  rw [Measure.map_apply (q s).measurable MeasurableSet.univ, Set.preimage_univ,
    show fsVolume e Set.univ = 1 from measure_univ] at hu
  exact (congrArg ENNReal.toReal hu).trans ENNReal.toReal_one

theorem integral_block (s : S) (a b : B) :
    (∫ y, L.block 0 (((Z₀) s).incl y) a b ∂((Z₀) s).measure) =
      -firstChern (A₁ s) 0 a b / ((k : ℝ) + 1) := by
  let e := (A.patch s (Classical.arbitrary (F.Fiber s))).frame
  have hd := induced_differentiable (K s) (j s) (A.diff s)
  have hr : Module.finrank ℂ G = k + 1 :=
    e.toLinearEquiv.finrank_eq.symm.trans (Affine.ambient_finrank _)
  change (∫ y, L.block 0 (J₀ s y) a b ∂((Z₀) s).measure) = _
  simp_rw [A.horizontal L s]
  rw [← integral_map_equiv,A.fiber_volume ind hΩ s e,
    invariant_line (Affine.fsVolume_invariant e) _ hd,hr,Nat.cast_add,Nat.cast_one]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T]

include H hη in
omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] [T2Space T] in
/-- The pointwise pushforward formula including arbitrary correction. -/
theorem transgression (ζ : Subfibrations.TwoForm B S) (s : S) (a b : B) :
    L.transgression (Z₀) ζ s a b =
      -firstChern (A₁ s) 0 a b / ((k : ℝ) + 1) - val ζ s ![a,b] := by
  have hG := H.hermitian_of_induces ind hΩ hη (show (0:ℝ) < 1 from one_pos)
  have he := (L.transgression_eq hη hG hΩ (Z₀) 0 s a b).trans
    (A.integral_block ind hΩ L s a b)
  unfold OrthogonalLift.transgression at he ⊢
  rw [A.volume_one ind hΩ s,one_mul] at he ⊢
  change _ - 0 = _ at he
  rw [sub_zero] at he
  rw [he]

include hη in
/-- The corrected exterior powers give the corresponding identity of
actual two-forms on the base, including the zero-dimensional fibers. -/
theorem pushforward [CompactSpace S] (ζ : Subfibrations.TwoForm B S) (s : S) (a b : B) :
    val (intrinsicTransgression hΩ (Z₀) ζ) s ![a,b] =
      -firstChern (A₁ s) 0 a b / ((k : ℝ) + 1) - val ζ s ![a,b] := by
  obtain ⟨U⟩ := F.exists_pureLift hη
  have hG := U.hermitian_of_induces ind hΩ hη (show (0:ℝ) < 1 from one_pos)
  obtain ⟨M⟩ := PureLift.exists_orthogonalLift hη hG
  rw [← M.transgression_eq_intrinsic hΩ (Z₀)]
  exact A.transgression ind hΩ U hη M ζ s a b

/-- The uncorrected transgressed degree of the projectivized
subbundle, computed by global integration of the exterior powers. -/
theorem canonical_degree_zero (hn : 0 < n₀) :
    F.canonicalDegree ind hΩ hη 0 =
      -(Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (A₁ s) 0)) / ((k : ℝ) + 1) := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  have he (s : S) (a b : B) : val (intrinsicTransgression hΩ (Z₀) 0) s ![a,b] =
      -firstChern (A₁ s) 0 a b / ((k : ℝ) + 1) := by
    rw [A.pushforward ind hΩ hη]
    exact sub_zero _
  change Bochner.twoDegree η hη (intrinsicTransgression hΩ (Z₀) 0) = _
  rw [Bochner.twoDegree,wedgeDegree_eq_degree hη hn,← wedgeVolume_eq_metric]
  simp only [Bochner.degree, Bochner.contraction, he, ← Finset.sum_div,Finset.sum_neg_distrib,
    integral_div, integral_neg]
  ring

include hη in
/-- Proposition 5.37. The correction is the normalized negative
first Chern form of the ambient gauge. Integrability is a consequence
of smoothness and compactness. -/
theorem projective_degree {ζ : Subfibrations.TwoForm B S} (hζ : SmoothTwo ζ)
    (mean : ∀ s a b, val ζ s ![a,b] = -firstChern (K s) 0 a b / Module.finrank ℂ E)
    (hn : 0 < n₀) :
    F.canonicalDegree ind hΩ hη ζ =
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (K s) 0) / Module.finrank ℂ E -
      Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (A₁ s) 0) / ((k : ℝ) + 1) := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  have hz : SmoothTwo (0 : Subfibrations.TwoForm B S) := by
    intro n p U ho hp
    exact contDiffOn_const (c := 0)
  have hr : SmoothTwo (intrinsicTransgression hΩ (Z₀) 0) := by
    have hf := P.smooth.comp F.smooth
    have hd := FiberAtlas.vertical_power_ne hf F.projection_surjective (Z₀)
    obtain ⟨D⟩ := FiberAtlas.exists_atlas hf F.projection_surjective (hΩ.pull F.smooth) hd
      (realReference W₀)
    unfold intrinsicTransgression
    rw [FiberAtlas.geometricCorrection_eq _ hf F.projection_surjective (hΩ.pull F.smooth)
      hd (hΩ.pull F.smooth) 0 D]
    intro n p U ho hp
    exact D.corrected_smooth hf (hΩ.pull F.smooth) hz p U ho hp
  have he : intrinsicTransgression hΩ (Z₀) ζ = intrinsicTransgression hΩ (Z₀) 0 - ζ := by
    funext s
    change val (intrinsicTransgression hΩ (Z₀) ζ) s =
      val (intrinsicTransgression hΩ (Z₀) 0) s - val ζ s
    apply two_ext
    intro a b
    change val (intrinsicTransgression hΩ (Z₀) ζ) s ![a,b] =
      val (intrinsicTransgression hΩ (Z₀) 0) s ![a,b] - val ζ s ![a,b]
    rw [A.pushforward ind hΩ hη,A.pushforward ind hΩ hη]
    change _ = (_ - 0) - _
    rw [sub_zero]
  have hz₁ : Bochner.twoDegree η hη ζ =
      -(Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (K s) 0)) / Module.finrank ℂ E := by
    rw [Bochner.twoDegree,wedgeDegree_eq_degree hη hn,← wedgeVolume_eq_metric]
    simp only [Bochner.degree, Bochner.contraction, mean, ← Finset.sum_div,
      Finset.sum_neg_distrib,integral_div,integral_neg]
    ring
  change Bochner.twoDegree η hη (intrinsicTransgression hΩ (Z₀) ζ) = _
  rw [he,Bochner.twoDegree_sub η hη hn hr hζ,hz₁]
  change F.canonicalDegree ind hΩ hη 0 - _ = _
  rw [A.canonical_degree_zero ind hΩ hη hn]
  ring

include ha law in
/-- Corollary 5.38 for every positive scale, from the affine coordinate
formula for the ambient dual tautological curvature. -/
theorem split_adiabatic (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) := by
  have hz : SmoothTwo (0 : Subfibrations.TwoForm B S) := by
    intro n p U ho hp
    exact contDiffOn_const (c := 0)
  rw [split_degree hs ha law ind hΩ H hη hz hn hl, A.canonical_degree_zero ind hΩ hη hn,
    show Module.finrank ℂ W₀ = k by simp [Affine.Model]]
  ring

end AffineAtlas

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
