import ComplexFiberBundle.Geometry.HodgeVariation.HiggsMovingTransition
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameContraction

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

namespace MovingFrames
open BundleTypes

variable {r : Q.Pts → Subtype (stablePair A j.e H e F)}
  {f : Frames Q (fun _ => P) κ Z} {γ : ℂ → Q.Pts} {t : ℂ}
  (M : MovingFrames (j := j) r f (γ t)) (pr : Principal A D H)


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets

variable (hc : ComplexSemisimple H e)
  (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) {n : ℕ}

def ψ (i : κ × ℂ) (z : ℂ) : Z :=
  deriv (fun s => M.coeff i (z,γ s)) t

def speed (i k : κ × ℂ) (z : ℂ) : Z :=
  rightSpeed H e (fun s => M.transitionAt pr i k (z,γ s)) t

omit [IsTopologicalGroup G] in
theorem joint_a (i : κ × ℂ) (x : S) (hi : x ∈ (M.l.e i).source) :
    jointAt (D := Q) (M.coeff i) (M.l.e i x,γ t) :=
  (M.family.2.1 _ _ _ (M.domain i _ ((M.l.e i).map_source hi))).2

include hc hγ in
theorem speed_cocycle (i k m : κ × ℂ) (x : S)
    (hi : x ∈ (M.l.e i).source) (hk : x ∈ (M.l.e k).source) (hm : x ∈ (M.l.e m).source) :
    M.speed pr i m (M.l.e i x) = M.speed pr i k (M.l.e i x) +
      adjointAt H e (M.U.ratio pr i (M.U.sectionAt k x)) (M.speed pr k m (M.l.e k x)) := by
  have hd := group_arc hc (M.transition_joint pr k m x hk hm) hγ
  unfold speed
  rw [← M.central_eq pr i k x hk, ← M.transition_eq pr i k x hi]
  apply transition_velocity hc (M.transition_joint pr i k x hi hk) hγ hd
  filter_upwards with s
  rw [M.transition_eq pr i m x hi,M.transition_eq pr i k x hi,M.transition_eq pr k m x hk,
    M.g_cocycle pr i k m]

variable [FiniteDimensional ℂ Z]

include hc hγ in
theorem speed_glue (i k : κ × ℂ) (x : S)
    (hi : x ∈ (M.l.e i).source) (hk : x ∈ (M.l.e k).source) :
    M.l.jac i k x • adjointAt H e (M.U.ratio pr i (M.U.sectionAt k x)) (M.ψ k (M.l.e k x)) =
      M.ψ i (M.l.e i x) +
        tangentBracket H e (M.U.table i (M.l.e i x)) (M.speed pr i k (M.l.e i x)) := by
  have hγ' : ContinuousAt γ t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hγ.continuousAt
  have hd := joint_coefficient_diff (M.joint_a k x hk) hγ
  have ha := hγ'.eventually (M.coeff_glue pr hc i k x hi hk)
  have he := higgs_overlap_velocity hc (M.transition_joint pr i k x hi hk) hγ hd
    (M.l.jac i k x) (a := fun s => M.coeff i (M.l.e i x,γ s)) ha
  rw [← M.central_eq pr i k x hk, ← M.transition_eq pr i k x hi,
    M.U.table_eq ((M.l.e i).map_source hi),M.φ_eq]
  exact he

/-- Čech data constructed from actual derivatives of a single family. -/
def frameJet (M : MovingFrames (j := j) r f (γ t)) (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    (B : Module.Basis (Fin n) ℂ Z) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    FrameJet (M.U.asPair pr hc (r (γ t)).property.1 B) := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨M.ψ,M.speed pr,?_,?_,?_,?_⟩
  · intro x i hi l
    exact l.toContinuousLinearMap.differentiableAt.comp _ (jointAt_deriv_hol (M.joint_a i x hi) hγ)
  · intro x i k hi hk l
    exact l.toContinuousLinearMap.differentiableAt.comp _
      (rightSpeed_hol hc (M.transition_joint pr i k x hi hk) hγ)
  · intro x i k m hi hk hm
    change M.speed pr i m (M.l.e i x) = M.speed pr i k (M.l.e i x) +
      (hc.groupFrame B).Ad (M.U.ratio pr i (M.U.sectionAt k x)) (M.speed pr k m (M.l.e k x))
    rw [hc.groupFrame_adj]
    exact M.speed_cocycle pr hc hγ i k m x hi hk hm
  · intro x i k hi hk
    change M.l.jac i k x •
      (hc.groupFrame B).Ad (M.U.ratio pr i (M.U.sectionAt k x)) (M.ψ k (M.l.e k x)) = _
    rw [hc.groupFrame_adj]
    exact M.speed_glue pr hc hγ i k x hi hk

theorem frameJet_velocity (B : Module.Basis (Fin n) ℂ Z)
    (i k : κ × ℂ) (x : S) (hi : x ∈ (M.l.e i).source) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let J := M.frameJet pr hc hγ B
    J.ψ i (M.l.e i x) =
      deriv (fun s => f.coeff i.1 (i.2,γ t) (j.e i.1 x,γ s)) t ∧
    J.r i k (M.l.e i x) =
      rightSpeed H e (fun s => M.g pr i k x (γ s)) t := by
  constructor
  · rw [M.refines.eq i]
    rfl
  · apply rightSpeed_congr
    filter_upwards with s
    exact M.transition_eq pr i k x hi _

end MovingFrames
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
