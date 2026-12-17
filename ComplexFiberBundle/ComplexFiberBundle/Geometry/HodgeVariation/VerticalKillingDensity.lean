import ComplexFiberBundle.Geometry.Energy.VerticalHarmonicSpace
import Batteries.Tactic.OpenPrivate

noncomputable section

open Complex LieAlgebra Filter Set
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}


/-- Coefficients modulo the antiholomorphic derivatives of global
canonical forms. All equalities of coefficients concern chart targets. -/
def exactDensities (j : CurveAtlas X ι) : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {a | ∃ ζ : ScalarOneForm j, ∀ i z, z ∈ (j.e i).target →
    a i z = dbar (ζ.coeff i) z}
  zero_mem' := by
    let ζ : ScalarOneForm j := ⟨0, fun _ _ _ => rfl, fun _ _ _ => contDiffAt_const,
      fun _ _ _ _ _ => (mul_zero _).symm⟩
    exact ⟨ζ,fun _ _ _ => (dbar_hol (differentiableAt_const (0:ℂ))).symm⟩
  add_mem' := by
    rintro a b ⟨α,hα⟩ ⟨β,hβ⟩
    let ζ : ScalarOneForm j :=
      { coeff := α.coeff + β.coeff
        off := by intro i z hz; simp [α.off i z hz,β.off i z hz]
        smooth := fun i z hz => (α.smooth i z hz).add (β.smooth i z hz)
        glue := by
          intro i k x hi hk
          simp only [Pi.add_apply,α.glue i k x hi hk,β.glue i k x hi hk,mul_add] }
    refine ⟨ζ,fun i z hz => ?_⟩
    change a i z + b i z = dbar (fun w => α.coeff i w + β.coeff i w) z
    rw [dbar_add ((α.smooth i z hz).differentiableAt one_ne_zero)
      ((β.smooth i z hz).differentiableAt one_ne_zero),hα i z hz,hβ i z hz]
  smul_mem' := by
    rintro c a ⟨α,hα⟩
    let ζ : ScalarOneForm j :=
      { coeff := c • α.coeff
        off := by intro i z hz; simp [α.off i z hz]
        smooth := fun i z hz => contDiffAt_const.mul (α.smooth i z hz)
        glue := by
          intro i k x hi hk
          simp only [Pi.smul_apply,smul_eq_mul,α.glue i k x hi hk]
          ring }
    refine ⟨ζ,fun i z hz => ?_⟩
    change c * a i z = dbar (fun w => c * α.coeff i w) z
    have hc : DifferentiableAt ℂ (fun _ => c) z := differentiableAt_const c
    rw [dbar_mul (hc.restrictScalars ℝ) ((α.smooth i z hz).differentiableAt one_ne_zero),
      dbar_hol hc,zero_mul,zero_add,hα i z hz]

abbrev DensityClass (j : CurveAtlas X ι) := (ι → ℂ → ℂ) ⧸ exactDensities j

/-- Alternating trace density on pairs of adjoint forms. The factor i
makes its evaluation against the signed adjoint swap positive. -/
def traceDensity (P : HiggsData J) (u v : Fields ι L) (i : ι) (z : ℂ) :=
  I * (P.reduction.pair (u.1 i z) (v.2 i z) - P.reduction.pair (u.2 i z) (v.1 i z))

omit [FiniteDimensional ℂ L] in
theorem traceDensity_swap (P : HiggsData J) (u v : Fields ι L) :
    traceDensity P u v = -traceDensity P v u := by
  funext i z
  simp only [traceDensity,Pi.neg_apply]
  rw [P.reduction.symmetric (u.1 i z),P.reduction.symmetric (u.2 i z)]
  ring

def traceClass (P : HiggsData J) (u v : Fields ι L) : DensityClass j :=
  (exactDensities j).mkQ (traceDensity P u v)

omit [FiniteDimensional ℂ L] in
theorem traceClass_swap (P : HiggsData J) (u v : Fields ι L) :
    traceClass P u v = -traceClass P v u := by
  rw [traceClass,traceClass,traceDensity_swap P u v,map_neg]

omit [FiniteDimensional ℂ L] in
/-- The full complex Green identity, retaining both real components. -/
theorem green_dbar {R : RealFormAtlas J} {Φ : HiggsField J} (k : CompactPairing R)
    (s : GaugeSection R) (t : Cocycle R Φ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    dbar ((greenForm k s t).coeff i) z =
      I * (k.form (R.covBar (s.val i) z) (t.val.2 i z) -
        k.form ⁅(scaledHiggs Φ).a i z, s.val i z⁆ (t.val.1 i z)) := by
  have h := pairing_rule k (s.val i) (t.val.2 i) z
    (s.property.2.1 i z hz) (t.property.2.1.2.1 i z hz)
  have ht := t.property.2.2 i z hz
  unfold doubleOne at ht
  have hi : DifferentiableAt ℂ (fun _ : ℂ => I) z := differentiableAt_const I
  change dbar (fun w => I * k.form (s.val i w) (t.val.2 i w)) z = _
  rw [dbar_mul (hi.restrictScalars ℝ) (h.1.differentiableAt (by simp)),
    dbar_hol hi,zero_mul,zero_add,h.2,← sub_eq_zero.mp ht,k.invariant,sub_neg_eq_add]

open private cycleInAtlas atlasGaugeStep from
  ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative

theorem trace_gauge_left (P : HiggsData J) (u v w : cycles P.H)
    (h : u-v ∈ gauges P.H) : traceClass P u.val w.val = traceClass P v.val w.val := by
  obtain ⟨s,hs⟩ := atlasGaugeStep P u v h
  rw [traceClass,traceClass,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨greenForm (reductionPairing P) s (cycleInAtlas P w),?_⟩
  intro i z hz
  rw [green_dbar _ _ _ i z hz,← (hs i z hz).1,← (hs i z hz).2]
  change traceDensity P u.val w.val i z - traceDensity P v.val w.val i z =
    I * (P.reduction.pair (u.val.1 i z - v.val.1 i z) (w.val.2 i z) -
      P.reduction.pair (u.val.2 i z - v.val.2 i z) (w.val.1 i z))
  simp only [traceDensity,map_sub,LinearMap.sub_apply]
  ring

theorem trace_gauge (P : HiggsData J) {u v u' v' : cycles P.H}
    (hu : u-u' ∈ gauges P.H) (hv : v-v' ∈ gauges P.H) :
    traceClass P u.val v.val = traceClass P u'.val v'.val := by
  rw [trace_gauge_left P _ _ _ hu,traceClass_swap P u'.val v.val,
    trace_gauge_left P _ _ _ hv,← traceClass_swap]


omit [FiniteDimensional ℂ L] in
theorem trace_add (P : HiggsData J) (u v w : Fields ι L) :
    traceClass P (u+v) w = traceClass P u w + traceClass P v w := by
  unfold traceClass
  rw [← map_add]
  apply congrArg
  funext i z
  simp only [traceDensity,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,LinearMap.add_apply]
  ring

omit [FiniteDimensional ℂ L] in
theorem trace_smul (P : HiggsData J) (a : ℂ) (u v : Fields ι L) :
    traceClass P (a • u) v = a • traceClass P u v := by
  unfold traceClass
  rw [← map_smul]
  apply congrArg
  funext i z
  change I * (P.reduction.pair (a • u.1 i z) (v.2 i z) -
    P.reduction.pair (a • u.2 i z) (v.1 i z)) = a * traceDensity P u v i z
  simp only [traceDensity,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- The vertical alternating pairing before integrating its density class. -/
def verticalForm (P : HiggsData J) : V P →ₗ[ℂ] V P →ₗ[ℂ] DensityClass j :=
  LinearMap.mk₂ ℂ (fun u v => traceClass P u.val v.val)
    (fun u v w => trace_add P u.val v.val w.val)
    (fun a u v => trace_smul P a u.val v.val)
    (fun u v w => by
      rw [traceClass_swap P u.val (v+w).val,traceClass_swap P u.val v.val,
        traceClass_swap P u.val w.val]
      change -traceClass P (v.val+w.val) u.val = _
      rw [trace_add P v.val w.val u.val,neg_add])
    (fun a u v => by
      rw [traceClass_swap P u.val (a • v).val,traceClass_swap P u.val v.val]
      change -traceClass P (a • v.val) u.val = _
      rw [trace_smul P a v.val u.val,smul_neg])

theorem vertical_alternating (P : HiggsData J) (u : V P) : verticalForm P u u = 0 := by
  change (exactDensities j).mkQ (traceDensity P u.val u.val) = 0
  have h : traceDensity P u.val u.val = 0 := by
    funext i z
    rw [traceDensity,P.reduction.symmetric (u.val.1 i z),sub_self,mul_zero]
    rfl
  rw [h,map_zero]

theorem trace_rotate (P : HiggsData J) (u : V P) (i : ι) (z : ℂ) :
    (traceDensity P u.val (A P u).val i z).re =
    (reductionPairing P).square i z (u.val.1 i z) +
      (reductionPairing P).square i z (u.val.2 i z) := by
  have he (a b : ℂ) : I * ((-I) * a - I * b) = a + b := by
    calc
      _ = -(I * I) * (a+b) := by ring
      _ = _ := by rw [I_mul_I,neg_neg,one_mul]
  rw [traceDensity,(A_apply P u i z).1,(A_apply P u i z).2,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,he,Complex.add_re]
  simp only [CompactPairing.square,reductionAtlas_adj]
  rfl

theorem vertical_injective [T2Space X] [CompactSpace X] (P : HiggsData J) :
    Function.Injective (verticalForm P) := by
  suffices h : ∀ u : V P, verticalForm P u = 0 → u = 0 by
    exact fun u v he => sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))
  intro u hu
  have he : (exactDensities j).mkQ (traceDensity P u.val (A P u).val) = 0 :=
    LinearMap.congr_fun hu (A P u)
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at he
  obtain ⟨ζ,hζ⟩ := he
  have hn (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      0 ≤ ζ.divergence i z ∧
      (ζ.divergence i z = 0 → u.val.1 i z = 0 ∧ u.val.2 i z = 0) := by
    rw [ScalarOneForm.divergence,← hζ i z hz,trace_rotate]
    obtain ⟨h₁,e₁⟩ := square_properties (reductionPairing P) i z hz (u.val.1 i z)
    obtain ⟨h₂,e₂⟩ := square_properties (reductionPairing P) i z hz (u.val.2 i z)
    exact ⟨add_nonneg h₁ h₂, fun h =>
      ⟨e₁ (le_antisymm ((le_add_of_nonneg_right h₂).trans h.le) h₁),
        e₂ (le_antisymm ((le_add_of_nonneg_left h₁).trans h.le) h₂)⟩⟩
  exact harmonic_ext (R := reductionAtlas P) (Φ := P.H) u (0 : V P) fun i z hz =>
    (hn i z hz).2 (ζ.divergence_eq_zero (fun k w hw => (hn k w hw).1) i z hz)

end ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
end
