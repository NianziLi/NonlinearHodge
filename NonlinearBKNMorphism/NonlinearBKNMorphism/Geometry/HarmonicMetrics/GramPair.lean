import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicQuotientIndependence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicInvariantSubspace
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu Matrix
namespace JointGram

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
local instance jointTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance jointModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance jointCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance jointCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

section Pair
variable {n : ℕ} {G H : Type*} [Group G] [Group H]
    (A : G × H →* HMat n)

def left := A.comp (MonoidHom.inl G H)
def right := A.comp (MonoidHom.inr G H)

theorem split (g : G) (h : H) : left A g * right A h = A (g,h) := by
  change A (g,1) * A (1,h) = _
  rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]

theorem commute (g : G) (h : H) : Commute (left A g) (right A h) := by
  rw [Commute,SemiconjBy,split]
  change A (g,h) = A (1,h) * A (g,1)
  rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]

variable (K : Subgroup G) (L : Subgroup H)
    (hU : ∀ k ∈ K, (left A k)ᴴ = left A (k⁻¹))
    (hV : ∀ k ∈ L, (right A k)ᴴ = right A (k⁻¹))
    (hC : ∀ x y, Commute (left A x) (right A y)ᴴ)

theorem both_star (x : G) (y : H) : Commute (left A x)ᴴ (right A y)ᴴ :=
  (commute A _ _).star_star

include hC in
theorem star_commute (x : G) (y : H) : Commute (left A x)ᴴ (right A y) := by
  have h := (hC x y).star_star
  rw [show star ((right A y)ᴴ) = right A y from conjTranspose_conjTranspose _] at h
  exact h

include hC in
theorem commute_gram (x : G ⧸ K) (y : H ⧸ L) :
    gram K (left A) x * gramInv L (right A) y = gramInv L (right A) y * gram K (left A) x :=
  ((star_commute A hC _ _).mul_right (both_star A _ _)).mul_left
    ((commute A _ _).mul_right (hC _ _)) |>.eq

private theorem swap_left {a b : HMat n} (h : Commute a b) (c : HMat n) :
    a * (b * c) = b * (a * c) := by rw [← mul_assoc,h.eq,mul_assoc]

include hC in
theorem gram_product_pos (x : G ⧸ K) (y : H ⧸ L) :
    (gram K (left A) x * gram L (right A) y).PosDef := by
  have e : gram K (left A) x * gram L (right A) y =
      (A (x.out⁻¹,y.out⁻¹))ᴴ * A (x.out⁻¹,y.out⁻¹) := by
    unfold gram
    rw [← split,conjTranspose_mul]
    simp only [mul_assoc]
    rw [swap_left (hC _ _),swap_left (both_star A _ _)]
  rw [e]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit ((Group.isUnit _).map A))

include hC hU hV in
theorem gram_product_translate (x : G ⧸ K) (y : H ⧸ L) (g : G) (h : H) :
    gram K (left A) (g • x) * gram L (right A) (h • y) =
      (A (g⁻¹,h⁻¹))ᴴ * (gram K (left A) x * gram L (right A) y) * A (g⁻¹,h⁻¹) := by
  let U := left A g⁻¹
  let V := right A h⁻¹
  let P := gram K (left A) x
  let Q := gram L (right A) y
  have hPV : Commute P Vᴴ := (both_star A _ _).mul_left (hC _ _)
  have hUQ : Commute U Q := (hC _ _).mul_right (commute A _ _)
  have hUV : Commute Uᴴ Vᴴ := both_star A _ _
  rw [gram_equivariant K (left A) hU,gram_equivariant L (right A) hV,← split,
    conjTranspose_mul]
  change Uᴴ * P * U * (Vᴴ * Q * V) = Vᴴ * Uᴴ * (P * Q) * (U * V)
  simp only [mul_assoc]
  rw [swap_left (show Commute U Vᴴ from hC _ _),swap_left hPV,swap_left hUV,
    swap_left hUQ]

end Pair

variable {n : ℕ} (G H : ComplexManifold.{u})
    [Group G.carrier] [Group H.carrier]
    [IsTopologicalGroup G.carrier] [IsTopologicalGroup H.carrier]
    (K : Subgroup G.carrier) (L : Subgroup H.carrier)
    (A : G.carrier × H.carrier →* HMat n)

theorem contMDiff_conjugate {T : ComplexManifold.{u}} {F : T.carrier → HMat n}
    (hF : ContMDiff 𝓘(ℂ,T.model) 𝓘(ℂ,HMat n) ∞ F) (P Q : HMat n) :
    ContMDiff 𝓘(ℂ,T.model) 𝓘(ℂ,HMat n) ∞ (fun t => P * F t * Q) := by
  let B := ((ContinuousLinearMap.mul ℂ (HMat n)).flip Q).comp (ContinuousLinearMap.mul ℂ (HMat n) P)
  exact B.contDiff.contMDiff.comp hF

/-- A single change of basis unitarizes the restrictions of an arbitrary
joint representation, without a faithfulness requirement. -/
theorem unitaryPair
    (hK : IsCompact (K : Set G.carrier)) (hL : IsCompact (L : Set H.carrier))
    (hl : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => A (g,1)))
    (hr : ContMDiff 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n) ∞ (fun h => A (1,h))) :
    ∃ (B : G.carrier × H.carrier →* HMat n) (P : (HMat n)ˣ),
      ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => left B g) ∧
      ContMDiff 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n) ∞ (fun h => right B h) ∧
      (∀ g ∈ K, (left B g)ᴴ = left B (g⁻¹)) ∧
      (∀ h ∈ L, (right B h)ᴴ = right B (h⁻¹)) ∧
      ∀ gh, B gh = P.val * A gh * (↑P⁻¹ : HMat n) := by
  have hc : Continuous A := by
    have h : (⇑A) = fun gh => left A gh.1 * right A gh.2 := funext fun _ => (split A _ _).symm
    rw [h]
    exact (hl.continuous.comp continuous_fst).mul (hr.continuous.comp continuous_snd)
  obtain ⟨P,hP⟩ := compactMatrixAverage (K.prod L) (hK.prod hL) A hc
  let B : G.carrier × H.carrier →* HMat n :=
    { toFun := fun gh => P.val * A gh * (↑P⁻¹ : HMat n)
      map_one' := by rw [map_one,mul_one]; exact P.val_inv
      map_mul' := fun x y => by
        rw [map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (↑P⁻¹ : HMat n) P.val,show (↑P⁻¹ : HMat n) * P.val = 1 from P.inv_val,one_mul] }
  refine ⟨B,P,contMDiff_conjugate (T := G) hl _ _,contMDiff_conjugate (T := H) hr _ _,
    ?_,?_,fun _ => rfl⟩
  · intro g hg
    have h : (B (g,1))ᴴ = B ((g,1)⁻¹) := hP (g,1) ⟨hg,L.one_mem⟩
    rw [Prod.inv_mk,inv_one] at h
    exact h
  · intro h hh
    have e : (B (1,h))ᴴ = B ((1,h)⁻¹) := hP (1,h) ⟨K.one_mem,hh⟩
    rw [Prod.inv_mk,inv_one] at e
    exact e

end JointGram
end ComplexFiberBundle.Geometry.HarmonicMetrics
end
