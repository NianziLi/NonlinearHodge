import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedFieldData

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

local notation "FJ" => 𝓘(ℝ,K)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "JH" => 𝓘(ℂ,H.model)

private theorem conjugateK_smooth (C : CompactLieInclusion H.model K H.carrier J) (k : J) :
    ContMDiff FJ FJ ∞ (fun u : J => k * u * k⁻¹) :=
  C.realMul.comp ((C.realMul.comp (contMDiff_const.prodMk contMDiff_id)).prodMk contMDiff_const)

private theorem conjugateG_hol (C : CompactLieInclusion H.model K H.carrier J) (k : J) :
    MDifferentiable JH JH (fun u => C.hom k * u * (C.hom k)⁻¹) :=
  C.complexMul.comp
    ((C.complexMul.comp (mdifferentiable_const.prodMk mdifferentiable_id)).prodMk
      mdifferentiable_const)

theorem adK_mul (C : CompactLieInclusion H.model K H.carrier J) (g h : J) (a : K) :
    adK C (g*h) a = adK C g (adK C h a) := by
  let u := fun k t : J => k * t * k⁻¹
  have he : u (g*h) = u g ∘ u h := by
    funext t
    simp only [u,Function.comp_apply,mul_inv_rev,mul_assoc]
  have d (k z : J) : MDifferentiableAt FJ FJ (u k) z :=
    (conjugateK_smooth C k z).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp 1 (d g (u h 1)) (d h 1)
  rw [← he,show u h 1 = 1 by simp [u]] at hcomp
  exact congrArg (fun L : K →L[ℝ] K => L a) hcomp

theorem adK_one (C : CompactLieInclusion H.model K H.carrier J) (a : K) :
    adK C 1 a = a := by
  unfold adK tangentD
  rw [show (fun u : J => 1 * u * (1:J)⁻¹) = id by funext u; simp, mfderiv_id]
  rfl

theorem adG_mul (C : CompactLieInclusion H.model K H.carrier J) (g h : J) (a : H.model) :
    adG C (g*h) a = adG C g (adG C h a) := by
  let u := fun (k : J) (t : H.carrier) => C.hom k * t * (C.hom k)⁻¹
  have he : u (g*h) = u g ∘ u h := by
    funext t
    simp only [u,Function.comp_apply,map_mul,mul_inv_rev,mul_assoc]
  have hcomp := mfderiv_comp 1 (conjugateG_hol C g (u h 1)) (conjugateG_hol C h 1)
  change mfderiv JH JH (u g ∘ u h) 1 = (mfderiv JH JH (u g) (u h 1)).comp
    (mfderiv JH JH (u h) 1) at hcomp
  rw [← he,show u h 1 = 1 by simp [u]] at hcomp
  exact congrArg (fun L : H.model →L[ℂ] H.model => L a) hcomp

theorem adG_one (C : CompactLieInclusion H.model K H.carrier J) (a : H.model) :
    adG C 1 a = a := by
  unfold adG tangentD
  rw [show (fun u : H.carrier => C.hom 1 * u * (C.hom 1)⁻¹) = id by funext u; simp,
    mfderiv_id]
  rfl

/-- Restriction of the complex adjoint action to the compact real form. -/
theorem adG_intertwines (C : CompactLieInclusion H.model K H.carrier J) (k : J) (a : K) :
    adG C k (tangentD ℝ K H.model (fun u => C.hom u) 1 a) =
      tangentD ℝ K H.model (fun u => C.hom u) 1 (adK C k a) := by
  let j := fun u : J => C.hom u
  let u := fun t : J => k * t * k⁻¹
  let U := fun t : H.carrier => C.hom k * t * (C.hom k)⁻¹
  have e : U ∘ j = j ∘ u := by
    funext t
    simp only [Function.comp_apply,j,u,U,map_mul,map_inv]
  have du : MDifferentiableAt FJ FJ u 1 :=
    (conjugateK_smooth C k 1).mdifferentiableAt (by simp)
  have dj (t : J) : MDifferentiableAt FJ 𝓘(ℝ,H.model) j t :=
    (C.smooth t).mdifferentiableAt (by simp)
  have dU : MDifferentiableAt JH JH U (j 1) := conjugateG_hol C k _
  have h := congrArg (fun f : J → H.carrier => tangentD ℝ K H.model f 1 a) e
  unfold tangentD at h
  rw [((mfderiv_real_of_holomorphic dU).comp 1 (dj 1).hasMFDerivAt).mfderiv,
    mfderiv_comp 1 (dj (u 1)) du] at h
  change tangentD ℂ H.model H.model U (j 1) (tangentD ℝ K H.model j 1 a) =
    tangentD ℝ K H.model j (u 1) (tangentD ℝ K K u 1 a) at h
  rw [show j 1 = 1 from C.hom.map_one, show u 1 = 1 by simp [u]] at h
  exact h

/-- Differentiating the group orbit identity determines the actual
pushforward, including the sign of the infinitesimal action. -/
theorem push_adG (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (k : J)
    (g : Y.carrier ≃ Y.carrier) (hg : ∀ y, g y = C.hom k • y) (a : H.model) :
    manifoldFiberPushforward (V := Y.model) g (tauG H Y a) = tauG H Y (adG C k a) := by
  funext w
  obtain ⟨y,rfl⟩ := g.surjective w
  rw [manifoldFiberPushforward_apply_image]
  let A := fun t : H.carrier => C.hom k * t * (C.hom k)⁻¹
  let O := fun (z : Y.carrier) (t : H.carrier) => t • z
  have dO (z : Y.carrier) : MDifferentiable JH JY (O z) :=
    Q.actionHol.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have dg : MDifferentiable JY JY g := by
    rw [show (g : Y.carrier → Y.carrier) = _ from funext hg]
    exact Q.actionHol.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  have dA : MDifferentiableAt JH JH A 1 := conjugateG_hol C k 1
  have he : O (g y) ∘ A = g ∘ O y := by
    funext t
    simp only [Function.comp_apply,hg,A,O,← mul_smul,inv_mul_cancel_right]
  have de := congrArg (fun f : H.carrier → Y.carrier => tangentD ℂ H.model Y.model f 1 a) he
  unfold tangentD at de
  rw [mfderiv_comp 1 (dO (g y) (A 1)) dA, mfderiv_comp 1 (dg (O y 1)) (dO y 1)] at de
  change tangentD ℂ H.model Y.model (O (g y)) (A 1) (tangentD ℂ H.model H.model A 1 a) =
    tangentD ℂ Y.model Y.model g (O y 1) (tangentD ℂ H.model Y.model (O y) 1 a) at de
  rw [show A 1 = 1 by simp [A],show O y 1 = y by simp [O]] at de
  change tangentD ℂ Y.model Y.model g y (-(tangentD ℂ H.model Y.model (O y) 1 a)) =
    - tangentD ℂ H.model Y.model (O (g y)) 1 (tangentD ℂ H.model H.model A 1 a)
  rw [map_neg,de]

theorem push_adK (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (k : J)
    (g : Y.carrier ≃ Y.carrier) (hg : ∀ y, g y = C.hom k • y) (a : K) :
    manifoldFiberPushforward (V := Y.model) g (tauK C Y a) = tauK C Y (adK C k a) := by
  rw [tauK_via_complex Q C a, push_adG Q C k g hg, adG_intertwines,
    tauK_via_complex Q C (adK C k a)]

/-- Differentiate conjugation in the second argument at the identity,
with the first argument varying. Since conjugation fixes the identity,
the resulting tangent vectors lie in a single fibre. -/
theorem smooth_adK [IsManifold FJ ∞ J]
    (C : CompactLieInclusion H.model K H.carrier J) (a : K) :
    ContMDiff FJ FJ ∞ (fun k => adK C k a) := by
  let Hc := fun p : J × J => p.1 * p.2 * p.1⁻¹
  let w : TangentBundle FJ J := ⟨1,a⟩
  let v := fun k : J => (⟨(k,1),((0:K),a)⟩ : TangentBundle (ModelWithCorners.prod FJ FJ) (J × J))
  have hz : ContMDiff FJ (ModelWithCorners.tangent FJ) ∞
      (fun k : J => (⟨k,0⟩ : TangentBundle FJ J)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace FJ)
  have hc : ContMDiff FJ (ModelWithCorners.tangent FJ) ∞ (fun _ : J => w) := contMDiff_const
  have hv : ContMDiff FJ (ModelWithCorners.prod FJ FJ).tangent ∞ v :=
    contMDiff_equivTangentBundleProd_symm.comp (hz.prodMk hc)
  have hH : ContMDiff (ModelWithCorners.prod FJ FJ) FJ ∞ Hc :=
    C.realMul.comp (C.realMul.prodMk (C.realInv.comp contMDiff_fst))
  have hT : ContMDiff FJ (ModelWithCorners.tangent FJ) ∞
      (fun k : J => (⟨1,adK C k a⟩ : TangentBundle FJ J)) := by
    have he : (fun k : J => (⟨1,adK C k a⟩ : TangentBundle FJ J)) =
        tangentMap (ModelWithCorners.prod FJ FJ) FJ Hc ∘ v := by
      funext k
      have hq : MDifferentiableAt FJ (ModelWithCorners.prod FJ FJ) (fun t : J => (k,t)) 1 :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have h := tangentMap_comp_at w ((hH (k,1)).mdifferentiableAt (by simp)) hq
      rw [tangentMap_prod_right] at h
      refine Eq.trans ?_ h
      change (⟨1,adK C k a⟩ : TangentBundle FJ J) =
        (⟨k * 1 * k⁻¹,adK C k a⟩ : TangentBundle FJ J)
      exact congrArg (fun z : J => (⟨z,adK C k a⟩ : TangentBundle FJ J))
        (show (1 : J) = k * 1 * k⁻¹ by simp)
    rw [he]
    exact (hH.contMDiff_tangentMap (by simp)).comp hv
  intro k
  have hu := Bundle.contMDiffAt_totalSpace_iff.mp (hT k)
  apply hu.2.congr_of_eventuallyEq
  filter_upwards with l
  exact (tangentCoordChange_self (I := FJ) (v := adK C l a)
    (mem_extChartAt_source (1:J))).symm

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
