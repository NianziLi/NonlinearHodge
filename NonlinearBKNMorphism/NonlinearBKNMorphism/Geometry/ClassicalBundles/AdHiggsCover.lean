import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdPseudoValue

/-!
# Recovering the principal Higgs action from a cover

The change of frame of an adjoint Higgs field follows from its lift law.
Its representatives therefore give an invariant vertical vector field
and recover the full local coefficient, including the tangent of the
centered inverse chart.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearBKNMorphism.Dolbeault

attribute [local instance] baseReal

theorem decode_real_complex (s : S.carrier) {z : S.model} (hz : z ∈ centeredTarget S s)
    (v : S.model) : mfderiv B B (decode S s) z v = baseVector S s z v := by
  have h₁ : MDifferentiableAt B B (chartAt S.model s).symm (z + chartAt S.model s s) :=
    (mdifferentiable_chart (I := B) s).symm.mdifferentiableAt hz
  have h₂ : DifferentiableAt ℝ (fun y : S.model => y + chartAt S.model s s) z :=
    differentiableAt_id.add_const _
  exact real_mfderiv_complex (decode_hol S hz) (h₁.comp z h₂.mdifferentiableAt) v

theorem baseVector_center (s : S.carrier) (v : S.model) : baseVector S s 0 v = v :=
  (decode_real_complex s (zero_mem_centeredTarget S s) v).symm.trans
    (DFunLike.congr_fun (decode_deriv s).mfderiv v)

variable (F : PrincipalCover D) (H : AdjointHiggsField D F)

def coverForm : AdForm D := fun t =>
  (adEval D (based D t (F t))).symm.toLinearMap.comp (H.T t t).toLinearMap

def coverHiggs : InvariantHiggs D := ofAdForm D (coverForm D F H)

theorem cover_eval (r t : S.carrier) (ht : t ∈ (F r).dom) (v : S.model) :
    adEval D (gaugeFrameAt D F r t ht) (toAdForm D (coverHiggs D F H) t v) =
      H.T r t v := by
  let _ := principalLieGroup D
  have he : toAdForm D (coverHiggs D F H) = coverForm D F H :=
    (higgsDescent D).apply_symm_apply _
  rw [he]
  let x := coverForm D F H t v
  have hx : adEval D (based D t (F t)) x = H.T t t v :=
    LinearEquiv.apply_symm_apply _ _
  have hc := adChange_eval D ⟨t,F t⟩ ⟨r,F r⟩ t (F t).mem ht x
  have h := higgs_change D (holomorphic_product G) F H r t t ht (F t).mem v
  simp only [form10,fromCenter_zero,baseVector_center] at h
  refine hc.symm.trans ?_
  change localAd G (transition D F r t t) (adEval D (based D t (F t)) x) = _
  rw [hx,localAd_eq_adjointD]
  exact h.symm

theorem cover_higgs_germ (s : S.carrier) (v : S.model) :
    pseudoHiggsCoeff D s (F s) (coverHiggs D F H) v =ᶠ[𝓝 0] form10 S G H.T s s v := by
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  filter_upwards [ht.eventually ((F s).open_dom.eventually_mem (F s).mem),
    (centeredTarget_open S s).eventually_mem (zero_mem_centeredTarget S s)] with z hz he
  let t := decode S s z
  have hw : mfderiv B B (decode S s) (encode S s t) v = baseVector S s z v :=
    (congrArg (fun x => (mfderiv B B (decode S s) x : S.model →L[ℝ] S.model) v)
      (encode_decode S he)).trans (decode_real_complex s he v)
  exact (frame_adCoordinates D ⟨s,F s⟩ t hz (higgsComponent D s (coverHiggs D F H) v t)).trans
    ((cover_eval D F H s t hz _).trans (congrArg (H.T s t) hw))

end NonlinearBKNMorphism.ClassicalBundles.Principal
