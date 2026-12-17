import ComplexFiberBundle.Geometry.HodgeVariation.GaugeAxisVelocity

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}

namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection

open RotateSemiharmonicLift.HiggsData

def normalizedField (W : TangentField j) : TangentField j where
  v i z := (2 * Complex.I) * W.v i z
  smooth i z hz := by
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => 2 * Complex.I) z := contDiffAt_const
    exact hc.mul (W.smooth i z hz)
  law i k x hi hk := by
    rw [mul_left_comm (j.jac i k x) (2 * Complex.I), W.law i k x hi hk]

omit [FiniteDimensional ℂ L] in
private theorem exact_field (V : TangentField j) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ScalarBar (V.v i) z ((exactRep V).v i z) := by
  have hd := (V.smooth i z hz).differentiableAt (by simp)
  refine ⟨_,hd.hasFDerivAt,?_⟩
  change _ = Complex.I * (_ - 2 * delBar (V.v i) z)
  unfold delBar
  ring_nf
  simp [Complex.I_sq]

/-- The curvature and Chern terms, as genuine global (0,1) and (1,0)
forms, for a smooth infinitesimal change of the bundle and curve. -/
theorem gauge_forms (P : HiggsData J) (V : TangentField j) (s : Sec J) :
    ∃ (b : Bar J) (ψ : Hol J), ∀ i z, z ∈ (j.e i).target →
      DbarAt (s.val i) z (b.val i z - ⁅adjointPart P i z,V.v i z • higgsPart P i z⁆) ∧
      ChernAt P i (fun w => V.v i w • higgsPart P i w) z
        (ψ.val i z - ⁅higgsPart P i z,s.val i z⁆) := by
  let q : Hol J := ⟨higgsPart P,q_form P⟩
  let u := contraction P V
  let k : Hol J := ⟨_,mixedBracket (adjSec P u) q⟩
  let l : Hol J := ⟨_,mixedBracket s q⟩
  obtain ⟨β,hβ⟩ := dbarSection s
  obtain ⟨p,hp⟩ := chernSection P u
  refine ⟨β + barStar P k,p - l,fun i z hz => ⟨?_,?_⟩⟩
  · change DbarAt (s.val i) z (β.val i z + P.dag i z
      ⁅P.dag i z (u.val i z),higgsPart P i z⁆ -
      ⁅P.dag i z (higgsPart P i z),u.val i z⁆)
    rw [dag_bracket P i z hz,dag_square,add_sub_cancel_right]
    exact hβ i z hz
  · change ChernAt P i (u.val i) z (p.val i z - ⁅s.val i z,higgsPart P i z⁆ -
      ⁅higgsPart P i z,s.val i z⁆)
    rw [← lie_skew (higgsPart P i z) (s.val i z),sub_neg_eq_add,sub_add_cancel]
    exact hp i z hz

/-- The Chern splitting in the actual projected field. -/
theorem gauge_frame (W : TangentField j) (r : FrameTerm D (fieldSymbol W)) :
    let V := normalizedField W
    let s := (2 * Complex.I) • restoreConnection M (fieldSymbol W) r
    let m := exactRep V
    ∃ (b : Bar J) (ψ : Hol J), ∀ i z, z ∈ (j.e i).target →
      ScalarBar (V.v i) z (m.v i z) ∧
      DbarAt (s.val i) z (b.val i z - ⁅adjointPart P i z,V.v i z • higgsPart P i z⁆) ∧
      ChernAt P i (fun w => V.v i w • higgsPart P i w) z
        (ψ.val i z - ⁅higgsPart P i z,s.val i z⁆) ∧
      DbarAt (fun w => (2 * Complex.I) • r.val i w) z
        (b.val i z - m.v i z • M.A i z) ∧
      DzAt (fun w => W.v i w • fullHiggs P i w) z
        (ψ.val i z - ⁅fullHiggs P i z,r.val i z⁆) := by
  intro V s m
  obtain ⟨b,ψ,h⟩ := gauge_forms P V s
  refine ⟨b,ψ,fun i z hz => ?_⟩
  have hm : ScalarBar (V.v i) z (m.v i z) := exact_field V i z hz
  obtain ⟨hb,hp⟩ := h i z hz
  have hr (w : ℂ) : s.val i w - V.v i w • M.A i w = (2 * Complex.I) • r.val i w := by
    change (2 * Complex.I) • (r.val i w + W.v i w • M.A i w) -
      ((2 * Complex.I) * W.v i w) • M.A i w = _
    rw [smul_add,mul_smul (2 * Complex.I) (W.v i w),add_sub_cancel_right]
  refine ⟨hm,hb,hp,?_,?_⟩
  · have dh := barTimesVector hm (M.curvature i z hz)
    have db := barMinus hb dh
    have hbr : ⁅adjointPart P i z,higgsPart P i z⁆ = -⁅higgsPart P i z,adjointPart P i z⁆ :=
      (lie_skew _ _).symm
    simp only [hr,lie_smul,hbr,smul_neg] at db
    convert db using 1
    abel
  · have dp := (chern_in_frame M i z hz _ _).mp hp
    have he : (fun w => W.v i w • fullHiggs P i w) =
        fun w => V.v i w • higgsPart P i w := by
      funext w
      change W.v i w • ((2 * Complex.I) • higgsPart P i w) =
        ((2 * Complex.I) * W.v i w) • higgsPart P i w
      rw [mul_comm (2 * Complex.I),mul_smul (W.v i w) (2 * Complex.I)]
    have ek : ⁅fullHiggs P i z,r.val i z⁆ =
        ⁅higgsPart P i z,s.val i z - V.v i z • M.A i z⁆ := by
      rw [hr,lie_smul]
      exact smul_lie (2 * Complex.I) (higgsPart P i z) (r.val i z)
    rw [he,ek,lie_sub,lie_smul,← lie_skew (higgsPart P i z) (M.A i z),smul_neg,
      sub_neg_eq_add,← sub_sub,← lie_smul]
    exact dp

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end


noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}

namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection

open RotateSemiharmonicLift.HiggsData

include M in
private theorem pull_components (W : TangentField j)
    (r : FrameTerm D (fieldSymbol W)) (m : BeltramiRep j)
    (B ψ : L) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hm : ScalarBar ((normalizedField W).v i) z (m.v i z))
    (hB : DbarAt (fun w => (2 * Complex.I) • r.val i w) z B)
    (hψ : DzAt (fun w => W.v i w • fullHiggs P i w) z (ψ - ⁅fullHiggs P i z,r.val i z⁆)) :
    ∃ (u : ℂ) (v : L), ScalarBar (W.v i) z u ∧ DbarAt (r.val i) z v ∧
      PullsStructure (m.v i z) 0 B 0 u v ∧
      PullsHiggs P i z m (zeroBase j) (W.v i) (r.val i z) ψ 0 := by
  have ha := mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero
  let α := 2 * Complex.I
  let u := α⁻¹ * m.v i z
  let v := α⁻¹ • B
  have eu : α * u = m.v i z := mul_inv_cancel_left₀ ha _
  have ev : α • v = B := smul_inv_smul₀ ha _
  refine ⟨u,v,?_,?_,?_,?_⟩
  · simpa only [normalizedField,inv_mul_cancel_left₀ ha] using hm.scale (2 * Complex.I)⁻¹
  · simpa only [inv_smul_smul₀ ha] using DbarAt.scale hB (2 * Complex.I)⁻¹
  · have e₂ : α = Complex.I + Complex.I := two_mul _
    unfold PullsStructure
    rw [← eu,← ev,e₂,add_mul,add_smul,neg_mul,neg_smul]
    constructor <;> abel
  · let y := beltramiHiggs P m i z
    refine ⟨y,0,y,ψ - ⁅fullHiggs P i z,r.val i z⁆,
      (type_variation_iff P m i z y).mpr rfl,?_,?_,hψ,by rw [add_zero],?_⟩
    · change (-Complex.I) • (0:L) + (0:ℂ) • _ = Complex.I • (0:L)
      simp
    · have h := barTimesVector hm (M.holomorphic i z hz)
      rw [smul_zero,add_zero] at h
      have eq : (fun w => W.v i w • fullHiggs P i w) =
          fun w => (normalizedField W).v i w • higgsPart P i w := by
        funext w
        change W.v i w • ((2 * Complex.I) • higgsPart P i w) =
          ((2 * Complex.I) * W.v i w) • higgsPart P i w
        rw [mul_comm (2 * Complex.I),mul_smul (W.v i w) (2 * Complex.I)]
      rw [eq]
      exact h
    · rw [sub_add_cancel,add_zero]

include hg hn in
/-- Exact reading of every classical infinitesimal principal orbit,
including the contribution of a nonzero field on the curve. -/
theorem velocity_form (X : fields A) :
    ∃ (V : TangentField j) (s : Sec J) (m : BeltramiRep j) (b : Bar J) (ψ : Hol J),
      ∀ i z, z ∈ (j.e i).target →
        ScalarBar (V.v i) z (m.v i z) ∧
        DbarAt (s.val i) z (b.val i z - ⁅adjointPart P i z,V.v i z • higgsPart P i z⁆) ∧
        ChernAt P i (fun w => V.v i w • higgsPart P i w) z
          (ψ.val i z - ⁅higgsPart P i z,s.val i z⁆) ∧
        readValue C (C.coefficient P) (fixedOrbit A p X) i z =
          ((m.v i z,C.τ.symm (b.val i z - m.v i z • M.A i z)),C.τ.symm (ψ.val i z)) := by
  let W := C.projected hg X.property
  let r := C.term hg X.property
  let V := normalizedField W
  let s := (2 * Complex.I) • restoreConnection M (fieldSymbol W) r
  let m := exactRep V
  obtain ⟨b,ψ,h⟩ := gauge_frame M W r
  let B := fun i z => b.val i z - m.v i z • M.A i z
  have hX : ∀ i z, z ∈ (j.e i).target → C.field X.val i z = (W.v i z,C.τ.symm (r.val i z)) := by
    intro i z hz
    have hr : r.val i z = C.τ (C.field X.val i z).2 := C.vertical_eq X.val i z hz
    rw [hr,C.τ.symm_apply_apply]
    rfl
  have hv := C.axis_of_velocities hg hn m (zeroBase j) B 0 ψ.val 0 W r
    (fun i z hz => pull_components M W r m (B i z) (ψ.val i z) i z hz
      (h i z hz).1 (h i z hz).2.2.2.1 (h i z hz).2.2.2.2) X hX
  refine ⟨V,s,m,b,ψ,fun i z hz => ?_⟩
  obtain ⟨hm,hb,hψ,_,_⟩ := h i z hz
  refine ⟨hm,hb,hψ,?_⟩
  simpa only [zeroBase,Pi.zero_apply,sub_zero] using hv i z hz

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
