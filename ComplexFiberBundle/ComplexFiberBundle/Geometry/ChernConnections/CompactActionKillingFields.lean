import ComplexFiberBundle.Geometry.ChernConnections.PrincipalChernData
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothColumns

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

theorem group_action_smooth
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier) :
    ContMDiff ((𝓘(ℝ,H.model)).prod (𝓘(ℝ,Y.model))) 𝓘(ℝ,Y.model) ∞
      (fun z : H.carrier × Y.carrier => z.1 • z.2) := by
  have prodReg : IsManifold ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,Y.model))) ⊤
      (H.carrier × Y.carrier) := inferInstance
  let : ChartedSpace (H.model × Y.model) (H.carrier × Y.carrier) :=
    prodChartedSpace H.model H.carrier Y.model Y.carrier
  let M : ComplexManifold.{0} :=
    { carrier := H.carrier × Y.carrier
      model := H.model × Y.model
      charted := prodChartedSpace H.model H.carrier Y.model Y.carrier
      smoothAtlas := by rw [modelWithCornersSelf_prod]; exact prodReg }
  let F : ComplexManifold.HolomorphicMap M Y :=
    ⟨fun z : H.carrier × Y.carrier => z.1 • z.2, by
      change MDifferentiable 𝓘(ℂ,H.model × Y.model) 𝓘(ℂ,Y.model)
        (fun z : H.carrier × Y.carrier => z.1 • z.2)
      rw [modelWithCornersSelf_prod]
      exact Q.actionHol⟩
  rw [← modelWithCornersSelf_prod]
  intro x
  have h : ContMDiffAt 𝓘(ℂ,H.model × Y.model) 𝓘(ℂ,Y.model) ∞
      (fun z : H.carrier × Y.carrier => z.1 • z.2) x := F.contMDiff_infty x
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

theorem compact_action_smooth
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) :
    ContMDiff ((𝓘(ℝ,K)).prod (𝓘(ℝ,Y.model))) 𝓘(ℝ,Y.model) ∞
      (fun z : J × Y.carrier => C.hom z.1 • z.2) := by
  exact (group_action_smooth Q).comp ((C.smooth.comp contMDiff_fst).prodMk contMDiff_snd)

private theorem action_hol
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (h : H.carrier) :
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun y : Y.carrier => h • y) :=
  Q.actionHol.comp (mdifferentiable_const.prodMk mdifferentiable_id)

private theorem orbit_smooth
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (y : Y.carrier) :
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,Y.model) ∞ (fun k : J => C.hom k • y) :=
  (compact_action_smooth Q C).comp (contMDiff_id.prodMk contMDiff_const)

private theorem conjugate_smooth
    (C : CompactLieInclusion H.model K H.carrier J) (k : J) :
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (fun h : J => k * h * k⁻¹) :=
  C.realMul.comp ((C.realMul.comp (contMDiff_const.prodMk contMDiff_id)).prodMk contMDiff_const)

private theorem push_into
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J)
    (k : J) (g : Y.carrier ≃ Y.carrier) (hg : ∀ y, g y = C.hom k • y)
    (u : LinearMap.range (tauK C Y)) :
    manifoldFiberPushforward (V := Y.model) g u.val ∈ LinearMap.range (tauK C Y) := by
  obtain ⟨ξ,hξ⟩ := u.property
  rw [← hξ]
  let A : J → J := fun h => k * h * k⁻¹
  have hA : A 1 = 1 := by simp [A]
  have dA : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,K) A 1 :=
    (conjugate_smooth C k 1).mdifferentiableAt (by simp)
  have dg : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) g := by
    rw [show (g : Y.carrier → Y.carrier) = _ from funext hg]
    exact action_hol Q (C.hom k)
  refine ⟨tangentD ℝ K K A 1 ξ,?_⟩
  funext w
  obtain ⟨y,rfl⟩ := g.surjective w
  rw [manifoldFiberPushforward_apply_image]
  let O := fun z : Y.carrier => fun h : J => C.hom h • z
  have dO (z : Y.carrier) (h : J) : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,Y.model) (O z) h :=
    (orbit_smooth Q C z h).mdifferentiableAt (by simp)
  have he : (O (g y)) ∘ A = g ∘ O y := by
    funext h
    simp only [Function.comp_apply,hg,A,O,map_mul,map_inv,← mul_smul,inv_mul_cancel_right]
  have de := congrArg (fun f : J → Y.carrier => tangentD ℝ K Y.model f 1 ξ) he
  have hg' := mfderiv_real_of_holomorphic (dg (O y 1))
  unfold tangentD at de
  rw [mfderiv_comp 1 (dO (g y) (A 1)) dA,
      (hg'.comp 1 (dO y 1).hasMFDerivAt).mfderiv] at de
  change tangentD ℝ K Y.model (O (g y)) (A 1) (tangentD ℝ K K A 1 ξ) =
    tangentD ℂ Y.model Y.model g (O y 1) (tangentD ℝ K Y.model (O y) 1 ξ) at de
  rw [hA,show O y 1 = y by simp [O]] at de
  change - tangentD ℝ K Y.model (O (g y)) 1 (tangentD ℝ K K A 1 ξ) =
    tangentD ℂ Y.model Y.model g y (-(tangentD ℝ K Y.model (O y) 1 ξ))
  rw [map_neg,de]

theorem push_tauK
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J)
    (k : J) (g : Y.carrier ≃ Y.carrier) (hg : ∀ y, g y = C.hom k • y) :
    Set.image (manifoldFiberPushforward (V := Y.model) g)
      ((LinearMap.range (tauK C Y)) : Set (Y.carrier → Y.model)) =
        (LinearMap.range (tauK C Y) : Set (Y.carrier → Y.model)) := by
  have hi : ∀ y, g.symm y = C.hom k⁻¹ • y := by
    intro y
    apply g.injective
    rw [g.apply_symm_apply,hg,map_inv,smul_inv_smul]
  apply (pushforward_eq_iff _ g _ _).mpr
  · exact ⟨push_into Q C k g hg,push_into Q C k⁻¹ g.symm hi⟩
  · rw [show (g : Y.carrier → Y.carrier) = _ from funext hg]
    exact action_hol Q (C.hom k)
  · rw [show (g.symm : Y.carrier → Y.carrier) = _ from funext hi]
    exact action_hol Q (C.hom k⁻¹)

section Derivative

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem fixFirst (a : B) (z : V) :
    HasFDerivAt (fun w : V => (a,w)) (ContinuousLinearMap.inr ℝ B V) z := by
  have h : HasFDerivAt (fun _ : V => a) (0 : V →L[ℝ] B) z :=
    hasFDerivAt_const _ _
  exact h.prodMk (ContinuousLinearMap.id ℝ V).hasFDerivAt

private theorem fixSecond (a : B) (z : V) :
    HasFDerivAt (fun t : B => (t,z)) (ContinuousLinearMap.inl ℝ B V) a := by
  have h : HasFDerivAt (fun _ : B => z) (0 : B →L[ℝ] V) a :=
    hasFDerivAt_const _ _
  exact (ContinuousLinearMap.id ℝ B).hasFDerivAt.prodMk h

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private theorem fiberScalar (F : B × V → V) (q : B × V)
    (hf : DifferentiableAt ℂ (fun z => F (q.1,z)) q.2) (c : ℂ) (w : V) :
    fderiv ℝ F q (0,c • w) = c • fderiv ℝ F q (0,w) := by
  by_cases h : DifferentiableAt ℝ F q
  · have he : (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ B V) =
        (fderiv ℂ (fun z => F (q.1,z)) q.2).restrictScalars ℝ :=
      (h.hasFDerivAt.comp q.2 (fixFirst q.1 q.2)).unique
        (hf.hasFDerivAt.restrictScalars ℝ)
    change ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ B V)) (c • w) =
      c • ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ B V)) w
    rw [he]
    exact map_smul (fderiv ℂ (fun z => F (q.1,z)) q.2) c w
  · simp [fderiv_zero_of_not_differentiableAt h]

private theorem parameterDerivativeHolomorphic (F : B × V → V) (a b : B) (z : V)
    (hF : ContDiffAt ℝ ∞ F (a,z))
    (hol : ∀ᶠ q : B × V in 𝓝 (a,z),
      DifferentiableAt ℂ (fun w => F (q.1,w)) q.2) :
    DifferentiableAt ℂ (fun w : V => fderiv ℝ F (a,w) (b,0)) z := by
  let D := fderiv ℝ (fderiv ℝ F) (a,z)
  let ev (u : B × V) : ((B × V) →L[ℝ] V) →L[ℝ] V :=
    ContinuousLinearMap.apply ℝ V u
  have hd' : ContDiffAt ℝ 1 (fderiv ℝ F) (a,z) :=
    hF.fderiv_right (by simp)
  have hd : HasFDerivAt (fderiv ℝ F) D (a,z) :=
    (hd'.differentiableAt (by simp)).hasFDerivAt
  have symmD : ∀ u v : B × V, D u v = D v u :=
    hF.isSymmSndFDerivAt (by simp)
  have de (u : B × V) : HasFDerivAt (fun q => fderiv ℝ F q u)
      ((ev u).comp D) (a,z) :=
    (ev u).hasFDerivAt.comp (a,z) hd
  let L : V →L[ℝ] V :=
    ((ev (b,0)).comp D).comp (ContinuousLinearMap.inr ℝ B V)
  have hr : HasFDerivAt (fun w : V => fderiv ℝ F (a,w) (b,0)) L z :=
    (de (b,0)).comp z (fixFirst a z)
  have hc (c : ℂ) (w : V) : L (c • w) = c • L w := by
    change D (0,c • w) (b,0) = c • D (0,w) (b,0)
    rw [symmD (0,c • w) (b,0), symmD (0,w) (b,0)]
    have he : (fun q => fderiv ℝ F q (0,c • w)) =ᶠ[𝓝 (a,z)]
        (fun q => c • fderiv ℝ F q (0,w)) := by
      filter_upwards [hol] with q hq
      exact fiberScalar F q hq c w
    let M : V →L[ℝ] V := (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
    have hm : HasFDerivAt (fun q => c • fderiv ℝ F q (0,w))
        (M.comp ((ev (0,w)).comp D)) (a,z) :=
      M.hasFDerivAt.comp (a,z) (de (0,w))
    have eqD := (de (0,c • w)).unique (hm.congr_of_eventuallyEq he)
    exact congrArg (fun T : (B × V) →L[ℝ] V => T (b,0)) eqD
  let LC : V →L[ℂ] V :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := hc
      cont := L.continuous }
  -- The real and complex derivatives have identical remainder estimates.
  refine ⟨LC, ?_⟩
  rw [hasFDerivAt_iff_isLittleO] at hr ⊢
  exact hr

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem killingDerivative (F : B × V → V) (a b : B) (z : V)
    (hF : ContDiffAt ℝ ∞ F (a,z)) (hid : ∀ᶠ w in 𝓝 z, F (a,w) = w)
    (G : V → V →L[ℝ] V →L[ℝ] ℝ) (hG : DifferentiableAt ℝ G z)
    (p q : V)
    (hiso : ∀ᶠ t in 𝓝 a, G (F (t,z)) (fderiv ℝ F (t,z) (0,p))
      (fderiv ℝ F (t,z) (0,q)) = G z p q) :
    let X := fun w : V => fderiv ℝ F (a,w) (b,0)
    fderiv ℝ (fun w => G w p q) z (X z) +
      G z (fderiv ℝ X z p) q + G z p (fderiv ℝ X z q) = 0 := by
  have hf := (hF.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hF.fderiv_right (m := 1) (by simp)).differentiableAt_one).hasFDerivAt
  have he : F (a,z) = z := hid.self_of_nhds
  have vert (u : V) : fderiv ℝ F (a,z) (0,u) = u := by
    have h : HasFDerivAt (fun w => F (a,w)) (ContinuousLinearMap.id ℝ V) z :=
      (hasFDerivAt_id _).congr_of_eventuallyEq hid
    exact congrArg (fun L : V →L[ℝ] V => L u) ((hf.comp z (fixFirst a z)).unique h)
  have gh : DifferentiableAt ℝ G (F (a,z)) := by rw [he]; exact hG
  have hp := hd.clm_apply (hasFDerivAt_const (0,p) (a,z))
  have hq := hd.clm_apply (hasFDerivAt_const (0,q) (a,z))
  have h := ((gh.hasFDerivAt.comp (a,z) hf).clm_apply hp).clm_apply hq
  have fix := (h.comp a (fixSecond a z)).unique
    ((hasFDerivAt_const (G z p q) a).congr_of_eventuallyEq hiso)
  have eq := congrArg (fun L : B →L[ℝ] ℝ => L b) fix
  have dh := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const p z)).clm_apply
    (hasFDerivAt_const q z)
  have dx := (hd.clm_apply (hasFDerivAt_const (b,0) (a,z))).comp z (fixFirst a z)
  have symmD := hF.isSymmSndFDerivAt (by simp)
  dsimp only
  simp only [Function.comp_def] at dx
  rw [dh.fderiv,dx.fderiv]
  simp only [Function.comp_apply,add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    zero_apply, map_zero, zero_add, he,vert] at eq ⊢
  rw [symmD (0,p) (b,0),symmD (0,q) (b,0)]
  convert eq using 1
  ring

end Derivative

section TensorChart

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace Z] [ChartedSpace V Z]

private def metricTensor (e : FiberCoordinate V Z) (m : KahlerMetric V Z) (w : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let d := tangentD ℝ V V e.map.symm w
  (m.tensor (e.map.symm w)).bilinearComp d d

private theorem metricSmooth [FiniteDimensional ℝ V] (e : FiberCoordinate V Z)
    (m : KahlerMetric V Z) (z : V) (hz : z ∈ e.map.target) :
    DifferentiableAt ℝ (metricTensor e m) z := by
  suffices ContDiffAt ℝ ∞ (metricTensor e m) z from this.differentiableAt (by simp)
  apply MultiComplexRegularity.contDiffAt_clm_of_apply
  intro u
  apply MultiComplexRegularity.contDiffAt_clm_of_apply
  intro v
  exact (m.smooth e u v).contDiffAt (e.map.open_target.mem_nhds hz)

private theorem coordinateCancel (e : FiberCoordinate V Z) (y : Z) (h : y ∈ e.map.source)
    (v : V) :
    tangentD ℝ V V e.map.symm (e.map y) (tangentD ℝ V V e.map y v) = v := by
  have hd := (e.smooth y h).mdifferentiableAt (by simp)
  have hi := (e.inverse_smooth _ (e.map.map_source h)).mdifferentiableAt (by simp)
  have he : (e.map.symm : V → Z) ∘ e.map =ᶠ[𝓝 y] id := by
    filter_upwards [e.map.open_source.mem_nhds h] with t ht
    exact e.map.left_inv ht
  have eq := he.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,V))
  rw [mfderiv_comp y hi hd,mfderiv_id] at eq
  exact congrArg (fun L : V →L[ℝ] V => L v) eq

end TensorChart

section SameChart

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace Z] [ChartedSpace V Z]

private theorem isometryIn (e : FiberCoordinate V Z) (m : KahlerMetric V Z)
    {g : Z → Z} (h : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,V) g)
    (hi : ∀ (y : Z) (p q : V), m.tensor (g y) (tangentD ℝ V V g y p)
      (tangentD ℝ V V g y q) = m.tensor y p q)
    {z : V} (hz : z ∈ e.map.target) (hg : g (e.map.symm z) ∈ e.map.source)
    (p q : V) :
    let f := fun w => e.map (g (e.map.symm w))
    metricTensor e m (f z) (fderiv ℝ f z p) (fderiv ℝ f z q) = metricTensor e m z p q := by
  let f : V → V := (e.map : Z → V) ∘ g ∘ e.map.symm
  have hd := (e.smooth _ hg).mdifferentiableAt (by simp)
  have he := (e.inverse_smooth z hz).mdifferentiableAt (by simp)
  have hchain := (hd.hasMFDerivAt.comp (e.map.symm z)
    (h (e.map.symm z)).hasMFDerivAt).comp z he.hasMFDerivAt
  have df (u : V) : fderiv ℝ f z u =
      tangentD ℝ V V e.map (g (e.map.symm z))
        (tangentD ℝ V V g (e.map.symm z) (tangentD ℝ V V e.map.symm z u)) := by
    have eq := hchain.mfderiv
    rw [mfderiv_eq_fderiv] at eq
    exact congrArg (fun L : V →L[ℝ] V => L u) eq
  change metricTensor e m (e.map (g (e.map.symm z))) (fderiv ℝ f z p)
    (fderiv ℝ f z q) = metricTensor e m z p q
  rw [df,df]
  unfold metricTensor
  simp only [ContinuousLinearMap.bilinearComp_apply, coordinateCancel e _ hg,
    e.map.left_inv hg, hi]

end SameChart

section MovingCoordinates

variable {V Z B L : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [TopologicalSpace Z] [ChartedSpace V Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace L] [ChartedSpace B L]

private theorem movingField
    (g : L → Z → Z) (s : L) (b : B)
    (smooth : ContMDiff ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞
      (fun p : L × Z => g p.1 p.2))
    (hol : ∀ t, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g t))
    (center : ∀ y, g s y = y)
    (m : KahlerMetric V Z)
    (iso : ∀ t y p q, m.tensor (g t y) (tangentD ℝ V V (g t) y p)
      (tangentD ℝ V V (g t) y q) = m.tensor y p q)
    (e : FiberCoordinate V Z) (z : V) (hz : z ∈ e.map.target) :
    let X := fieldIn e (fun y => tangentD ℝ B V (fun t => g t y) s b)
    let G := metricIn e m.tensor
    DifferentiableAt ℂ X z ∧ ∀ p q : V, fderiv ℝ (G p q) z (X z) +
      G (fderiv ℝ X z p) q z + G p (fderiv ℝ X z q) z = 0 := by
  let a := chartAt B s s
  let r := (chartAt B s).symm
  have hr : ContinuousAt r a := (chartAt B s).continuousOn_symm.continuousAt
    ((chartAt B s).open_target.mem_nhds ((chartAt B s).map_source (mem_chart_source B s)))
  have hra : r a = s := (chartAt B s).left_inv (mem_chart_source B s)
  let F : B × V → V := fun t => e.map (g (r t.1) (e.map.symm t.2))
  have src (w : V) (hw : w ∈ e.map.target) : g s (e.map.symm w) ∈ e.map.source := by
    rw [center]; exact e.map.map_target hw
  have smF (w : V) (hw : w ∈ e.map.target) : ContDiffAt ℝ ∞ F (a,w) := by
    have pf : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) 𝓘(ℝ,B) ∞
        (fun p : L × V => p.1) (s,w) := contMDiff_fst _
    have ps : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞
        (fun p : L × V => p.2) (s,w) := contMDiff_snd _
    have hp : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) ∞
        (fun p : L × V => (p.1,e.map.symm p.2)) (s,w) :=
      pf.prodMk ((e.inverse_smooth w hw).comp (s,w) ps)
    have hh : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞
        (fun p : L × V => e.map (g p.1 (e.map.symm p.2))) (s,w) :=
      (e.smooth _ (src w hw)).comp (s,w) ((smooth _).comp (s,w) hp)
    have hd : ContDiffWithinAt ℝ ∞ F (Set.range (id : B × V → B × V)) (a,w) :=
      (contMDiffAt_iff.mp hh).2
    exact hd.contDiffAt (by simp)
  have ct : ContinuousAt (fun p : B × V => g (r p.1) (e.map.symm p.2)) (a,z) := by
    have hf : ContinuousAt (fun p : B × V => r p.1) (a,z) :=
      by
        refine ContinuousAt.comp ?_ (show ContinuousAt (fun w : B × V => w.1) (a,z)
          from continuousAt_fst)
        exact hr
    have hs : ContinuousAt (fun p : B × V => e.map.symm p.2) (a,z) :=
      (e.inverse_smooth z hz).continuousAt.comp continuousAt_snd
    change ContinuousAt ((fun p : L × Z => g p.1 p.2) ∘
      (fun p : B × V => (r p.1,e.map.symm p.2))) (a,z)
    refine ContinuousAt.comp ?_ (hf.prodMk hs)
    exact (smooth (r a,e.map.symm z)).continuousAt
  have hs : ∀ᶠ p : B × V in 𝓝 (a,z), g (r p.1) (e.map.symm p.2) ∈ e.map.source :=
    ct (e.map.open_source.mem_nhds (by change g (r a) (e.map.symm z) ∈ _; rw [hra]; exact src z hz))
  have ht : ∀ᶠ q : B × V in 𝓝 (a,z), q.2 ∈ e.map.target :=
    continuousAt_snd (e.map.open_target.mem_nhds hz)
  have hslices : ∀ᶠ q : B × V in 𝓝 (a,z),
      DifferentiableAt ℂ (fun w => F (q.1,w)) q.2 := by
    filter_upwards [hs,ht] with q hq hw
    have hh : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (fun w => F (q.1,w)) q.2 :=
      (e.holomorphic _ hq).comp q.2 (((hol (r q.1)) _).comp q.2 (e.inverse_holomorphic _ hw))
    exact (hh.hasMFDerivAt.2.hasFDerivAt (by simp)).differentiableAt
  let X := fieldIn e (fun y => tangentD ℝ B V (fun t => g t y) s b)
  have eqX : X =ᶠ[𝓝 z] (fun w => fderiv ℝ F (a,w) (b,0)) := by
    filter_upwards [e.map.open_target.mem_nhds hz] with w hw
    let k : L → Z := fun t => g t (e.map.symm w)
    have pair : ContMDiffAt 𝓘(ℝ,B) ((𝓘(ℝ,B)).prod (𝓘(ℝ,V))) ∞
        (fun t : L => (t,e.map.symm w)) s := contMDiffAt_id.prodMk contMDiffAt_const
    have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,V) k s :=
      ((smooth _).comp s pair).mdifferentiableAt (by simp)
    have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.map (k s) :=
      (e.smooth _ (src w hw)).mdifferentiableAt (by simp)
    have d1 : HasFDerivAt (fun t : B => F (t,w))
        (tangentD ℝ B V ((e.map : Z → V) ∘ k) s) a :=
      (he.comp s hk).hasMFDerivAt.2.hasFDerivAt (by simp)
    have d2 := ((smF w hw).differentiableAt (by simp)).hasFDerivAt.comp a (fixSecond a w)
    have eqD := d1.unique d2
    unfold tangentD at eqD
    rw [mfderiv_comp s he hk] at eqD
    have eqb := congrArg (fun L : B →L[ℝ] V => L b) eqD
    change tangentD ℝ V V e.map (k s) (tangentD ℝ B V k s b) =
      fderiv ℝ F (a,w) (b,0) at eqb
    rw [show k s = e.map.symm w from center _] at eqb
    exact eqb
  refine ⟨(parameterDerivativeHolomorphic F a b z (smF z hz) hslices).congr_of_eventuallyEq eqX,?_⟩
  intro p q
  have hid : ∀ᶠ w in 𝓝 z, F (a,w) = w := by
    filter_upwards [e.map.open_target.mem_nhds hz] with w hw
    simp only [F,hra,center,e.map.right_inv hw]
  have hiso : ∀ᶠ t in 𝓝 a, metricTensor e m (F (t,z)) (fderiv ℝ F (t,z) (0,p))
      (fderiv ℝ F (t,z) (0,q)) = metricTensor e m z p q := by
    have ds : ContDiffAt ℝ 1 F (a,z) := (smF z hz).of_le (by simp)
    have ne : Tendsto (fun t => (t,z)) (𝓝 a) (𝓝 (a,z)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ne.eventually hs, ne.eventually (ds.eventually (by simp))] with t hp hd
    have dv (u : V) : fderiv ℝ F (t,z) (0,u) = fderiv ℝ (fun w => F (t,w)) z u :=
      congrArg (fun L : V →L[ℝ] V => L u)
        ((hd.differentiableAt_one.hasFDerivAt.comp z (fixFirst t z)).fderiv.symm)
    rw [dv,dv]
    exact isometryIn e m (fun y => (mfderiv_real_of_holomorphic (hol (r t) y)).mdifferentiableAt)
      (iso (r t)) hz hp p q
  change fderiv ℝ (fun w => metricTensor e m w p q) z (X z) +
      metricTensor e m z (fderiv ℝ X z p) q + metricTensor e m z p (fderiv ℝ X z q) = 0
  rw [eqX.eq_of_nhds,eqX.fderiv_eq]
  exact killingDerivative F a b z (smF z hz) hid _ (metricSmooth e m z hz) p q hiso

end MovingCoordinates

theorem tauK_fields
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J)
    (m : KahlerMetric Y.model Y.carrier) (hm : IsometricAction C m) :
    ∀ a : LinearMap.range (tauK C Y), HolomorphicField a.val ∧ KillingField m a.val := by
  intro a
  obtain ⟨ξ,hξ⟩ := a.property
  let : FiniteDimensional ℝ Y.model := FiniteDimensional.trans ℝ ℂ Y.model
  let g : J → Y.carrier → Y.carrier := fun k y => C.hom k • y
  have h (e : FiberCoordinate Y.model Y.carrier) (z : Y.model) (hz : z ∈ e.map.target) :=
    movingField g 1 (-ξ) (compact_action_smooth Q C)
      (fun k => action_hol Q (C.hom k)) (fun y => by simp [g]) m hm e z hz
  have eq : a.val = (fun y => tangentD ℝ K Y.model (fun k => g k y) 1 (-ξ)) := by
    rw [← hξ]
    funext y
    rw [map_neg]
    rfl
  rw [eq]
  exact ⟨fun e z hz => (h e z hz).1,fun e z hz => (h e z hz).2⟩

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
