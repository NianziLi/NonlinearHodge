import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeNormal

/-!
Holomorphic trivializations directly on the actual complex (1,0)
vertical tangent spaces and the relative tangent image. These use the
complex coordinates of the total space and the differential of the given
immersion, without a chosen metric or abstract replacement bundle.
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
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

namespace ImmersedFamily
variable (F : ImmersedFamily I D T)
local notation "A" => B × V


open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections
open NonlinearHodge.PaperGeometry

variable {W N : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup N] [NormedSpace ℂ N]

/-- Complex frames in which the relative tangent image is a fixed
coordinate summand. -/
structure HolomorphicFlag (W N : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup N] [NormedSpace ℂ N] where
  source : T → Set T
  isOpen : ∀ i, IsOpen (source i)
  mem : ∀ i, i ∈ source i
  frame : ∀ i x, x ∈ source i → P.T10 (F.u x) ≃ₗ[ℂ] W × N
  tangent : ∀ i x (h : x ∈ source i) (a : P.T10 (F.u x)),
    a ∈ F.tangent10 x ↔ (frame i x h a).2 = 0
  change : T → T → T → W × N →L[ℂ] W × N
  reads : ∀ i j x (hi : x ∈ source i) (hj : x ∈ source j) (a : P.T10 (F.u x)),
    change i j x (frame i x hi a) = frame j x hj a
  regular : ∀ i j x, x ∈ source i → x ∈ source j →
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,W × N →L[ℂ] W × N) ∞ (change i j) x

section Read
variable [NormedSpace ℝ W] [NormedSpace ℝ N] [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ ℂ N]

private def readComplex {x : T} (e : A →ₗ[ℝ] B × W × N)
    (hr : ∀ v, e (I.endomorphism (F.u x) v) = Complex.I • e v) :
    P.T10 (F.u x) →ₗ[ℂ] W × N where
  toFun a := (e (F.rep x a)).2
  map_add' a b := by rw [F.rep_add,map_add]; rfl
  map_smul' z a := by
    change (e (F.rep x (z • a))).2 = z • _
    rw [F.rep_smul,map_add,map_smul,map_smul,hr,complex_smul_split z]
    rfl

private def frameComplex {x : T} (e : A →ₗ[ℝ] B × W × N)
    (hr : ∀ v, e (I.endomorphism (F.u x) v) = Complex.I • e v)
    (hb : Function.Bijective e) (hv : ∀ v, F.AlongVertical x v ↔ (e v).1 = 0) :
    P.T10 (F.u x) ≃ₗ[ℂ] W × N := by
  apply LinearEquiv.ofBijective (F.readComplex e hr)
  constructor
  · intro a b he
    have h (w : P.T10 (F.u x)) : (e (F.rep x w)).1 = 0 :=
      (hv _).mp (realVertical P (F.u x) w).property
    exact F.rep_injective x (hb.1 (Prod.ext ((h a).trans (h b).symm) he))
  · intro z
    obtain ⟨v,hv'⟩ := hb.2 (0,z)
    exact ⟨graph10 P (F.u x) ⟨v,(hv v).mpr (congrArg Prod.fst hv')⟩,congrArg Prod.snd hv'⟩

end Read

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]

local notation "K₀" => RankModel ℂ (Module.finrank ℂ D - Module.finrank ℂ B)
local notation "N₀" => RankModel ℂ (Module.finrank ℂ G - Module.finrank ℂ D)
local notation "R₀" => B × K₀ × N₀

set_option maxHeartbeats 780000 in
/-- Integrability and holomorphicity give holomorphic coordinates on the
actual pullback and on the image of the relative differential. -/
theorem holomorphic_flag (C : Cover I.endomorphism G)
    (hu : ∀ x v, F.du x (Complex.I • v) = I.J (F.u x) (F.du x v)) :
    Nonempty (F.HolomorphicFlag K₀ N₀) := by
  let _ := FiniteDimensional.completeSpace ℂ G
  let Z := F.complexData C hu
  choose c hc using fun i => matrix (d := Z.d i) (p := Z.p i)
    (Z.injective i) (Z.onto i)
    ((eventually_mem_set.mpr (Z.near i)).mono (Z.smooth_d i))
    ((eventually_mem_set.mpr (Z.near i)).mono (Z.smooth_p i))
  choose U hU ho hx using fun i =>
    mem_nhds_iff.mp ((eventually_mem_set.mpr (Z.near i)).and (hc i))
  let e (i x : T) := ((c i x).restrictScalars ℝ).toLinearMap.comp (Z.forward i x)
  have hr (i x : T) (hi : x ∈ U i) (v : A) :
      e i x (I.endomorphism (F.u x) v) = Complex.I • e i x v := by
    have h : Z.forward i x (I.endomorphism (F.u x) v) =
        Complex.I • Z.forward i x v :=
      (C.atPoint (F.u i)).cr (F.u x) (hU i hi).1.1.2 v
    exact (congrArg (c i x) h).trans (map_smul (c i x) Complex.I _)
  have hb (i x : T) (hi : x ∈ U i) : Function.Bijective (e i x) := by
    have hinv := (hU i hi).2.1
    obtain ⟨L,hL⟩ := hinv
    have hc' : Function.Bijective (c i x) := by rw [← hL]; exact L.bijective
    exact hc'.comp ⟨(Z.left i x (hU i hi).1).injective,(Z.right i x (hU i hi).1).surjective⟩
  have hv (i x : T) (hi : x ∈ U i) (v : A) : F.AlongVertical x v ↔ (e i x v).1 = 0 := by
    change F.AlongVertical x v ↔ (c i x (Z.forward i x v)).1 = 0
    rw [(hU i hi).2.2.2.1,Z.base i x (hU i hi).1]
  let frame i x hi := F.frameComplex (e i x) (hr i x hi) (hb i x hi) (hv i x hi)
  let L (i j x : T) := (c j x).comp ((Z.change i j x).comp (c i x).inverse)
  let p := ContinuousLinearMap.snd ℂ B (K₀ × N₀)
  let q := ContinuousLinearMap.inr ℂ B (K₀ × N₀)
  refine ⟨⟨U,ho,hx,frame,?_,fun i j x => p.comp ((L i j x).comp q),?_,?_⟩⟩
  · intro i x hi a
    change a ∈ F.tangent10 x ↔ (c i x (Z.forward i x (F.rep x a))).2.2 = 0
    rw [F.mem_tangent10,Z.fiber i x (hU i hi).1,(hU i hi).2.2.2.2]
    exact and_iff_right (realVertical P (F.u x) a).property
  · intro i j x hi hj a
    have he : q (frame i x hi a) = c i x (Z.forward i x (F.rep x a)) :=
      Prod.ext ((hv i x hi _).mp (realVertical P (F.u x) a).property).symm rfl
    change p (c j x (Z.change i j x ((c i x).inverse (q (frame i x hi a))))) = _
    rw [he,(hU i hi).2.1.inverse_apply_eq.mpr rfl,Z.reads i j x (hU i hi).1 (hU j hj).1,
      Z.left i x (hU i hi).1]
    rfl
  · intro i j x hi hj
    have hL : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,R₀ →L[ℂ] R₀) ∞ (L i j) x :=
      (hU j hj).2.2.1.clm_comp ((Z.regular i j x (hU i hi).1 (hU j hj).1).clm_comp
        ((hU i hi).2.1.contDiffAt_map_inverse.comp_contMDiffAt (hU i hi).2.2.1))
    exact contMDiffAt_const.clm_comp (hL.clm_comp contMDiffAt_const)

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
