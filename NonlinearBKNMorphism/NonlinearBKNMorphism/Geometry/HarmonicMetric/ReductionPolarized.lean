import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionDegree
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelAverage
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelTranslate

/-!
# Example 3.7 from an anticanonical polarization of the model fiber

The polarizing metric on the model need not be invariant. Average its
logarithmic ratio to the volume over the compact reduction group. Its
curvature is unchanged, and the induced metric on the relative
anticanonical power yields the polarized degree formula.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


open Graphs.Hamiltonian


open private smooth_action from NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar
open private secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

variable {Ω : TwoForm E Y} (hΩ : Isometric Q i base g Ω)

include hΩ in
theorem preserves (r : R) (k : J) (y : Y) (v w : E) :
    val Ω (i.hom k • y) ![D E E (fun z => i.hom k • z) y v,D E E (fun z => i.hom k • z) y w] =
      val Ω y ![v,w] := by
  let a := fun z : Y => i.hom k • z
  let s := i.bundle.act (r,k)
  let f := fun z : Y => Q.q (i.inc r,z)
  let q := fun z : Y => Q.q (i.inc s,z)
  have he : f ∘ a = q :=
    funext fun z => (Q.orbits _ _ _ _).mpr ⟨i.hom k,i.intertwines r k,rfl⟩
  have ha : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) a y :=
    (secondAxis (((smooth_action Q) (i.hom k,y)).mdifferentiableAt (by simp))).1
  have hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,A) f (a y) :=
    (secondAxis ((Q.smoothQ (i.inc r,a y)).mdifferentiableAt (by simp))).1
  have hm := mfderiv_comp y hf ha
  rw [he] at hm
  have eq (x x' : X) (h : x = x') (u v : verticalSpace B E F.f x)
      (u' v' : verticalSpace B E F.f x') (hu : u.val = u'.val) (hv : v.val = v'.val) :
      g.omegaRel.form x u v = g.omegaRel.form x' u' v' := by
    subst x'
    rw [Subtype.ext hu,Subtype.ext hv]
  rw [← hΩ r,← hΩ s y]
  exact eq _ _ (congrFun he y) _ _ _ _ (DFunLike.congr_fun hm.symm v) (DFunLike.congr_fun hm.symm w)

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [LieGroup 𝓘(ℝ,K) ∞ J]
  [CompactSpace J] [T2Space J]
  [IsManifold 𝓘(ℝ,W) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
  (hs : i.split)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])
  {n : ℕ} (hn : 0 < n) (M : Bochner.Line.Atlas E Y) (hM : Anticanonical M n) (hc : M.c₁ = Ω)
  [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier] [CompactSpace S.carrier]
  (ΩS : TwoForm S.model S.carrier) (hΩS : Subfibrations.Hermitian (baseComplex S.model S.carrier) ΩS)

local instance baseReal : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance baseDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

include hs hp hΩ hn hM hc in
theorem degree_of_polarization [Nonempty S.carrier] (hdim : 0 < Module.finrank ℂ B)
    (hclosed : ClosedPowerOn ΩS (Module.finrank ℂ B - 1)) :
    PolarizedDegree Q i hd ΩS hΩS Ω n := by
  let a := fun (k : J) (y : Y) => i.hom k • y
  have ha : ContMDiff (𝓘(ℝ,K).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ a.uncurry :=
    (smooth_action Q).comp ((i.homSmooth.comp contMDiff_fst).prodMk contMDiff_snd)
  have hh (k : J) : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (a k) :=
    fun y => (secondAxis (Q.actionHol (i.hom k,y))).1
  have hmul (k l : J) : a (k*l) = a k ∘ a l := by
    funext y
    simp only [a,Function.comp_apply,map_mul,mul_smul]
  have ho : Subfibrations.Hermitian (baseComplex E Y) Ω := by
    refine ⟨hc ▸ M.smooth_c₁,hc ▸ M.type_c₁,?_⟩
    rintro ⟨y,v⟩ hv
    exact hp y v hv
  obtain ⟨s⟩ := ‹Nonempty S.carrier›
  obtain ⟨_,b,_⟩ := i.bundle.frames s
  have ht (k : J) : ModelClass Ω (correction Ω M n ∘ a k) n :=
    translated_class Ω ho (a k) (hh k) (preserves Q i base g hΩ (b s) k) M hn hM hc
  let _ : IsTopologicalGroup J := {
    continuous_mul := (contMDiff_mul 𝓘(ℝ,K) ∞ («G» := J)).continuous
    continuous_inv := (contMDiff_inv 𝓘(ℝ,K) ∞ («G» := J)).continuous }
  obtain ⟨w,hw,hi,hm⟩ := averaged_class Ω ho a (action_family a ha) hmul _
    (correction_smooth Ω ho M hn hM) ht
  exact degree_of_reduction Q i base hd g hs hΩ hp n w hw hi hm ΩS hΩS hdim hclosed

end NonlinearBKNMorphism.Polarized.Principal
