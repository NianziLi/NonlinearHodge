import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldGluing
import ComplexFiberBundle.Geometry.ChernConnections.ChernEvaluationSmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Smoothness of the Chern lift on the actual tangent bundle -/

noncomputable section

open Complex Filter Set Bundle
open scoped BigOperators ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S Y E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S} {K : Submodule ℝ (Y → V)} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)

variable [IsManifold 𝓘(ℝ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S]

variable (F : FullUnitaryAtlas (B := B) K f Γ ι)

/-- Smooth evaluation of the prescribed vertical Dolbeault coefficient
as a section of the true fiber tangent bundle. -/
def FullUnitaryAtlas.OperatorSmooth (i : ι) : Prop :=
  ContMDiffOn IA TY ∞
    (fun t : TangentBundle IS S × Y =>
      (⟨t.2,(F.coeff i t.1.proj t.1.snd).val t.2⟩ : TangentBundle IY Y))
    {t | (t.1.proj,t.2) ∈ (F.frame i).map.target}

/-- Evaluation at a fixed fiber point in an actual tangent chart recovers
the smooth scalar coefficient observables on the whole base patch. -/
theorem FullUnitaryAtlas.smooth_coefficient_test
    (i : ι) (smooth : F.OperatorSmooth i) (z : Y) :
    ContMDiffOn TS IY ∞
      (fun a : TangentBundle IS S => (F.coeff i a.proj a.snd).val z)
      {a | a.proj ∈ (F.frame i).base} := by
  let incl : TangentBundle IS S → TangentBundle IS S × Y := fun a => (a,z)
  have hi : ContMDiff TS IA ∞ incl := contMDiff_id.prodMk contMDiff_const
  have mi : MapsTo incl {a | a.proj ∈ (F.frame i).base}
      {t | (t.1.proj,t.2) ∈ (F.frame i).map.target} :=
    fun _ h => ((F.frame i).target_iff _).mpr h
  have h := smooth.comp hi.contMDiffOn mi
  intro a ha
  have test := Bundle.contMDiffWithinAt_totalSpace_iff.mp (h a ha)
  have idfiber (v : V) :
      (trivializationAt V (TangentSpace IY) z (⟨z,v⟩ : TangentBundle IY Y)).2 = v := by
    change tangentCoordChange IY z z z v = v
    exact tangentCoordChange_self (mem_extChartAt_source (I := IY) z)
  simpa only [Function.comp_def,incl,idfiber] using test.2

variable (direct : ∀ a : K, I • a.val ∈ K → a = 0)

include direct in
/-- Smooth evaluation detects every scalar linear functional of the
coefficient, since full-fiber charts allow testing at every fiber point. -/
theorem FullUnitaryAtlas.smooth_all_coefficient_tests [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ V] (i : ι) (smooth : F.OperatorSmooth i)
    (L : Module.Dual ℝ (ComplexSpan K)) :
    ContMDiffOn TS 𝓘(ℝ,ℝ) ∞
      (fun a : TangentBundle IS S => L (F.coeff i a.proj a.snd)) {a | a.proj ∈ (F.frame i).base} := by
  letI : FiniteDimensional ℝ (ComplexSpan K) := (split K direct).finiteDimensional
  let test (j : Y × (V →L[ℝ] ℝ)) : Module.Dual ℝ (ComplexSpan K) :=
    j.2.toLinearMap.comp ((LinearMap.proj j.1).comp (ComplexSpan K).subtype)
  apply contMDiffOn_of_linear_tests test
  · intro v hv
    apply Subtype.ext
    funext z
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro A
    exact hv (z,LinearMap.toContinuousLinearMap A)
  · intro j
    change ContMDiffOn TS 𝓘(ℝ,ℝ) ∞
      (fun a : TangentBundle IS S => j.2 ((F.coeff i a.proj a.snd).val j.1)) _
    have hc : ContMDiffOn IY 𝓘(ℝ,ℝ) ∞ j.2 univ := j.2.contDiff.contMDiff.contMDiffOn
    exact hc.comp (F.smooth_coefficient_test i smooth j.1) (mapsTo_univ _ _)

/-- The real Chern coefficient written as a field on the model fiber. -/
def FullUnitaryAtlas.realCoefficient (i : ι) (s : S) (b : B) : Y → V :=
  (conjugate K direct (F.coeff i s b)).val + (F.coeff i s b).val

omit [IsManifold 𝓘(ℝ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] in
/-- In each unitary frame the real vertical component is an
infinitesimal symmetry in the prescribed real subspace. -/
theorem FullUnitaryAtlas.realCoefficient_mem (i : ι) (s : S) (b : B) :
    F.realCoefficient direct i s b ∈ K :=
  conjugate_add_mem_real K direct (F.coeff i s b)

/-- Smooth evaluation of the real coefficient on the true fiber tangent
bundle, obtained by expanding only the real part in a finite basis. -/
theorem FullUnitaryAtlas.smooth_realCoefficient [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ V] (i : ι)
    (smooth : F.OperatorSmooth i)
    (fields : ∀ a : K, ContMDiff IY TY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle IY Y))) :
    ContMDiffOn IA TY ∞
      (fun t : TangentBundle IS S × Y =>
        (⟨t.2,F.realCoefficient direct i t.1.proj t.1.snd t.2⟩ : TangentBundle IY Y))
      {t | (t.1.proj,t.2) ∈ (F.frame i).map.target} := by
  let U : Set (TangentBundle IS S × Y) := {t | (t.1.proj,t.2) ∈ (F.frame i).map.target}
  let e := Module.finBasis ℝ K
  let realPart := (LinearMap.fst ℝ K K).comp (split K direct).symm.toLinearMap
  let re (j : Fin (Module.finrank ℝ K)) (t : TangentBundle IS S × Y) :=
    e.coord j (realPart (F.coeff i t.1.proj t.1.snd))
  have hre (j : Fin (Module.finrank ℝ K)) : ContMDiffOn IA 𝓘(ℝ,ℝ) ∞ (re j) U := by
    refine (F.smooth_all_coefficient_tests direct i smooth ((e.coord j).comp realPart)).comp
      (contMDiff_fst.contMDiffOn) ?_
    exact fun t ht => ((F.frame i).target_iff (t.1.proj,t.2)).mp ht
  have expanded (t : TangentBundle IS S × Y) :
      F.realCoefficient direct i t.1.proj t.1.snd =
        (∑ j, re j t • (e j).val) + ∑ j, re j t • (e j).val := by
    let w := F.coeff i t.1.proj t.1.snd
    let u := (split K direct).symm w
    have eq : w = split K direct u := ((split K direct).apply_symm_apply w).symm
    have eu : (∑ j, re j t • (e j).val) = u.1.val := by
      change ∑ j, (e.coord j u.1) • (e j).val = u.1.val
      have he := congrArg (fun a : K => K.subtype a) (e.sum_repr u.1)
      simpa only [map_sum,map_smul] using! he
    change (conjugate K direct w).val + w.val = _
    rw [eu, eq, conjugate_split]
    change (u.1.val + I • (-u.2.val)) + (u.1.val + I • u.2.val) = _
    rw [smul_neg]
    abel
  intro t ht
  let z₀ := t.2
  let τ := trivializationAt V (TangentSpace IY) z₀
  let vals (j : Fin (Module.finrank ℝ K)) (p : TangentBundle IS S × Y) :=
    (τ (⟨p.2,(e j).val p.2⟩ : TangentBundle IY Y)).2
  have hval (j : Fin (Module.finrank ℝ K)) : ContMDiffWithinAt IA IY ∞ (vals j) U t := by
    have h := (Bundle.contMDiffAt_totalSpace_iff.mp (fields (e j) z₀)).2
    have hz : ContMDiffAt IA IY ∞ Prod.snd t := contMDiffAt_snd
    exact (h.comp t hz).contMDiffWithinAt
  have hs : ContMDiffWithinAt IA IY ∞
      (fun p => ∑ j, re j p • vals j p) U t := by
    exact ContMDiffWithinAt.sum (fun j _ => (hre j t ht).smul (hval j))
  apply Bundle.contMDiffWithinAt_totalSpace_iff.mpr
  refine ⟨contMDiffWithinAt_snd,?_⟩
  have calculate (p : TangentBundle IS S × Y) (hp : p.2 ∈ τ.baseSet) :
      (τ (⟨p.2,F.realCoefficient direct i p.1.proj p.1.snd p.2⟩ : TangentBundle IY Y)).2 =
        (∑ j, re j p • vals j p) + ∑ j, re j p • vals j p := by
    let L : V →ₗ[ℝ] V := τ.linearMapAt ℝ p.2
    have at_eq (v : V) : L v = (τ (⟨p.2,v⟩ : TangentBundle IY Y)).2 := by
      simpa only [if_pos hp] using!
        (Trivialization.linearMapAt_apply (R := ℝ) τ (show TangentSpace IY p.2 from v))
    have hv (j : Fin (Module.finrank ℝ K)) : L ((e j).val p.2) = vals j p := at_eq _
    rw [← at_eq, expanded]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul, hv]
  have hc : z₀ ∈ τ.baseSet := mem_baseSet_trivializationAt V (TangentSpace IY) z₀
  apply (hs.add hs).congr_of_eventuallyEq ?_ (calculate t hc)
  have hnear : ∀ᶠ p : TangentBundle IS S × Y in 𝓝[U] t, p.2 ∈ τ.baseSet :=
    mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.eventually_mem (τ.open_baseSet.mem_nhds hc))
  filter_upwards [hnear] with p hp using calculate p hp


section Global

variable [IsManifold 𝓘(ℝ,E) ∞ X]

local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "PB" => (ModelWithCorners.prod IX 𝓘(ℝ,B))

omit [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,E) ∞ X] in
/-- The canonical map from a pullback tangent bundle to the tangent
bundle it pulls back is smooth over a smooth base map. -/
private theorem tangentPullback_lift_smooth (proj : C(X,S))
    (hproj : ContMDiff IX IS ∞ proj) :
    ContMDiff PB TS ∞ (@Pullback.lift S B (TangentSpace IS) X proj) := by
  intro p
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨?_,?_⟩
  · change ContMDiffAt PB IS ∞ (proj ∘ Bundle.TotalSpace.proj) p
    exact (hproj _).comp p (Bundle.contMDiffAt_proj _)
  · exact ((Bundle.contMDiffAt_totalSpace_iff
        (f := (id : TotalSpace B (proj *ᵖ (TangentSpace IS)) → _)) (x₀ := p)).mp
      contMDiffAt_id).2

/-- The global horizontal lift as a smooth map from the pullback of the
base tangent bundle into the original total-space tangent bundle. -/
theorem FullUnitaryAtlas.horizontal_smooth [FiniteDimensional ℝ K] [FiniteDimensional ℝ V]
    (proj : C(X,S)) (hproj : ContMDiff IX IS ∞ proj)
    (G : FullUnitaryAtlas (B := B) K (proj : X → S) Γ ι)
    (smooth : ∀ i, G.OperatorSmooth i)
    (fields : ∀ a : K, ContMDiff IY TY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle IY Y))) :
    ContMDiff PB TX ∞
      (fun p : TotalSpace B (proj *ᵖ (TangentSpace IS)) =>
        (⟨p.proj,FullUnitaryAtlas.horizontal (E := E) direct G p.proj p.snd⟩ : TangentBundle IX X)) := by
  let P := TotalSpace B (proj *ᵖ (TangentSpace IS))
  intro p
  obtain ⟨i,hi⟩ := G.covers p.proj
  let U := G.frame i
  let lift : P → TangentBundle IS S := Pullback.lift proj
  let pt : P → S × Y := fun q => U.map q.proj
  let eval : P → TangentBundle IS S × Y := fun q => (lift q,(pt q).2)
  let R : TangentBundle IS S × Y → TangentBundle IY Y := fun q =>
    ⟨q.2,G.realCoefficient direct i q.1.proj q.1.snd q.2⟩
  let swap := (equivTangentBundleProd IS S IY Y).symm
  let W : P → TangentBundle IP (S × Y) := fun q => swap (lift q,R (eval q))
  let T := tangentMapWithin IP IX U.map.symm U.map.target
  have hlift : ContMDiffAt PB TS ∞ lift p := tangentPullback_lift_smooth proj hproj p
  have hpt : ContMDiffAt PB IP ∞ pt p :=
    (U.smooth.contMDiffAt (U.map.open_source.mem_nhds hi)).comp p (Bundle.contMDiffAt_proj _)
  have he : ContMDiffAt PB IA ∞ eval p := hlift.prodMk (contMDiffAt_snd.comp p hpt)
  have point (q : P) (hq : q.proj ∈ U.map.source) : ((lift q).proj, (pt q).2) = pt q := by
    refine Prod.ext ?_ rfl
    exact (U.over q.proj hq).symm
  have openEval : IsOpen {q : TangentBundle IS S × Y | (q.1.proj,q.2) ∈ U.map.target} :=
    U.map.open_target.preimage (((FiberBundle.continuous_proj B (TangentSpace IS)).comp
      continuous_fst).prodMk continuous_snd)
  have heval := (G.smooth_realCoefficient direct i (smooth i) fields).contMDiffAt
    (openEval.mem_nhds (show eval p ∈ _ from by
      show ((lift p).proj,(pt p).2) ∈ U.map.target
      rw [point p hi]
      exact U.map.map_source hi))
  have hW : ContMDiffAt PB TP ∞ W p :=
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt).comp p
      (hlift.prodMk (heval.comp p he))
  have openProj : IsOpen (Bundle.TotalSpace.proj ⁻¹' U.map.target : Set (TangentBundle IP _)) :=
    U.map.open_target.preimage (FiberBundle.continuous_proj _ _)
  have memW : W p ∈ (Bundle.TotalSpace.proj ⁻¹' U.map.target : Set (TangentBundle IP _)) := by
    change ((lift p).proj,(pt p).2) ∈ U.map.target
    rw [point p hi]
    exact U.map.map_source hi
  have hT : ContMDiffAt TP TX ∞ T (W p) :=
    (U.inverse_smooth.contMDiffOn_tangentMapWithin (by simp) U.map.open_target.uniqueMDiffOn).contMDiffAt
      (openProj.mem_nhds memW)
  apply (hT.comp p hW).congr_of_eventuallyEq
  filter_upwards [(Pullback.continuous_proj B (TangentSpace IS) proj).continuousAt.eventually_mem
    (U.map.open_source.mem_nhds hi)] with q hq
  have hTgt := U.map.map_source hq
  have hbase : (T (W q)).proj = q.proj := by
    change U.map.symm ((lift q).proj,(pt q).2) = q.proj
    rw [point q hq]
    exact U.map.left_inv hq
  refine Bundle.TotalSpace.ext hbase.symm (heq_of_eq ?_)
  erw [G.horizontal_eq direct i hq]
  change U.localChern direct (G.coeff i) q.proj q.snd =
    mfderivWithin IP IX U.map.symm U.map.target ((lift q).proj,(pt q).2)
      (q.snd,G.realCoefficient direct i (proj q.proj) q.snd (pt q).2)
  rw [point q hq, mfderivWithin_of_mem_nhds (U.map.open_target.mem_nhds hTgt)]
  rfl

end Global

end NonlinearHodge.PaperGeometry.ChernConnection

