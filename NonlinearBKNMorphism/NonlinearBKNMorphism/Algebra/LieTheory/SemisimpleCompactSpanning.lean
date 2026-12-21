import NonlinearBKNMorphism.Algebra.LieTheory.MaximalCompactAdjoint
import NonlinearBKNMorphism.Algebra.LieTheory.OneParameterExtension
import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Algebra.LieGroups.CartanConjugation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

/-- Extend a complex additive germ by extending on the two real axes.
Local commutation propagates to global commutation on both axes. -/
theorem extendComplex {M : Type*} [Group M] (f : ℂ → M) (f0 : f 0 = 1)
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), f (p.1+p.2) = f p.1 * f p.2) :
    ∃ d : ℂ →+ Additive M, evalLine d =ᶠ[𝓝 0] f := by
  let i (t : ℝ) := (t : ℂ)
  let j (t : ℝ) := (t : ℂ) * Complex.I
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using hi.mul (tendsto_const_nhds (x := Complex.I))
  have hi0 : i 0 = 0 := Complex.ofReal_zero
  have hj0 : j 0 = 0 := by simp [j]
  have addi (a b : ℝ) : i (a+b) = i a + i b := Complex.ofReal_add a b
  have addj (a b : ℝ) : j (a+b) = j a + j b := by simp only [j,Complex.ofReal_add,add_mul]
  have along (u : ℝ → ℂ) (hu : Tendsto u (𝓝 0) (𝓝 0))
      (hu0 : u 0 = 0) (add : ∀ a b, u (a+b) = u a + u b) :
      ∃ g : ℝ → M, g 0 = 1 ∧ (∀ a b, g (a+b) = g a * g b) ∧
        g =ᶠ[𝓝 0] (fun t => f (u t)) := by
    apply RealCenter.extendLocal _ (by rw [hu0,f0])
    have hv : Tendsto (fun p : ℝ × ℝ => (u p.1,u p.2)) (𝓝 (0,0)) (𝓝 (0,0)) :=
      (hu.comp (continuous_fst.tendsto ((0:ℝ),(0:ℝ)))).prodMk_nhds (hu.comp (continuous_snd.tendsto ((0:ℝ),(0:ℝ))))
    filter_upwards [hv.eventually h] with p hp
    rw [add]
    exact hp
  obtain ⟨a,a0,aa,ea⟩ := along i hi hi0 addi
  obtain ⟨b,b0,bb,eb⟩ := along j hj hj0 addj
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  have small : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ y : ℝ, Commute (a x) (b y) := by
    filter_upwards [hi hs,hi ht,ea] with x hxs hxt hx
    refine RealCenter.extendProperty _ ?_ ?_
    · filter_upwards [hj hs,hj ht,eb] with y hys hyt hy
      change a x * b y = b y * a x
      have e : f (i x + j y) = f (i x) * f (j y) := hst (show (i x,j y) ∈ s ×ˢ t from ⟨hxs,hyt⟩)
      have g : f (j y + i x) = f (j y) * f (i x) := hst (show (j y,i x) ∈ s ×ˢ t from ⟨hys,hxt⟩)
      rw [hx, hy, ← e, ← g,add_comm]
    · intro u v hu hv
      rw [bb]
      exact hu.mul_right hv
  have co (x y : ℝ) : Commute (a x) (b y) := by
    refine RealCenter.extendProperty (fun t => Commute (a t) (b y)) ?_ ?_ x
    · exact small.mono fun t ht => ht y
    · intro u v hu hv
      rw [aa]
      exact hu.mul_left hv
  let d : ℂ →+ Additive M :=
    { toFun := fun z => Additive.ofMul (a z.re * b z.im)
      map_zero' := congrArg Additive.ofMul (by simp [a0,b0] : a (0:ℂ).re * b (0:ℂ).im = 1)
      map_add' := by
        intro z w
        apply congrArg Additive.ofMul
        rw [Complex.add_re, Complex.add_im, aa,bb]
        exact (co _ _).mul_mul_mul_comm _ _ }
  have re : Tendsto Complex.re (𝓝 0) (𝓝 0) := Complex.continuous_re.tendsto 0
  have im : Tendsto Complex.im (𝓝 0) (𝓝 0) := Complex.continuous_im.tendsto 0
  refine ⟨d,?_⟩
  filter_upwards [re.eventually ea,im.eventually eb,
    ((hi.comp re).prodMk_nhds (hj.comp im)).eventually h] with z hz hw he
  change a z.re * b z.im = f z
  change f (i z.re + j z.im) = f (i z.re) * f (j z.im) at he
  rw [hz,hw,← he]
  exact congrArg f (Complex.re_add_im z)


section Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [SMulCommClass ℂ ℝ E]
    [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ (Op E)]

/-- Extend the real-time unitary flow of a skew-adjoint derivation
holomorphically, with values in the connected bracket automorphism group. -/
theorem derivationLine (B : E →L[ℂ] Op E) (H : Herm E) (D : Op E)
    (hd : IsDerivation B D) (hs : H.dag D + D = 0) :
    ∃ c : ℂ → Op E, c 0 = 1 ∧ HasDerivAt c D 0 ∧
      (∀ z w, c (z+w) = c z * c w) ∧ (∀ z, c z ∈ identityAut B) ∧
      ∀ t : ℝ, H.gram (c (t : ℂ)) = 1 := by
  have hn : H.dag D = -D := by
    rw [← sub_eq_zero, sub_neg_eq_add]
    exact hs
  have hi : H.dag (Complex.I • D) = Complex.I • D := by
    rw [H.dag_smul, Complex.conj_I, hn, neg_smul, smul_neg, neg_neg]
  obtain ⟨b,l,hl⟩ := H.self_diagonal (Complex.I • D) hi
  let r (i : Index E) : ℂ := -Complex.I * (l i : ℂ)
  have ev (i : Index E) : D (b.val i) = r i • b.val i := by
    calc
      _ = (-Complex.I) • ((Complex.I • D : Op E) (b.val i)) := by
        rw [smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = r i • b.val i := by rw [hl i, smul_smul]
  let w (t : ℂ) (i : Index E) := Complex.exp (t • r i)
  let c (t : ℂ) := H.spec b (w t)
  have cw : Continuous w := by
    apply continuous_pi
    intro i
    exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have dw : HasDerivAt w r 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := ((hasDerivAt_id (0:ℂ)).mul_const (r i)).cexp
    change HasDerivAt (fun x : ℂ => Complex.exp (x * r i)) (r i) 0
    simp only [id_eq,zero_mul,Complex.exp_zero,one_mul] at h
    exact h
  have cc : Continuous c := (H.spec b).continuous.comp cw
  have dc : HasDerivAt c (H.spec b r) 0 :=
    (H.spec b).hasFDerivAt.comp_hasDerivAt 0 dw
  rw [H.spec_eq b D r ev] at dc
  have c0 : c 0 = 1 := by
    apply H.op_ext b
    intro i
    change H.spec b (w 0) (b.val i) = (1 : Op E) (b.val i)
    rw [H.spec_basis]
    change _ = b.val i
    simp [w]
  have cm (s t : ℂ) : c s * c t = c (s + t) := by
    apply H.op_ext b
    intro i
    change H.spec b (w s) (H.spec b (w t) (b.val i)) = H.spec b (w (s + t)) (b.val i)
    rw [H.spec_basis, map_smul, H.spec_basis, H.spec_basis, smul_smul]
    have e : w t i * w s i = w (s + t) i := by
      simp only [w, add_smul, Complex.exp_add]
      exact mul_comm _ _
    rw [e]
  have ci (t : ℂ) : c (-t) * c t = 1 := by rw [cm, neg_add_cancel, c0]
  have cp (t : ℂ) : Preserves B (c t) := by
    apply H.preserves_of_frame b
    intro i j
    have e : D (B (b.val i) (b.val j)) =
        (r i + r j) • B (b.val i) (b.val j) := by
      rw [hd (b.val i) (b.val j), ev i, ev j, map_smul B,
        smul_apply, map_smul (B (b.val i)), add_smul]
    change H.spec b (w t) (B (b.val i) (b.val j)) =
      B (H.spec b (w t) (b.val i)) (H.spec b (w t) (b.val j))
    rw [H.spec_basis, H.spec_basis, map_smul B, smul_apply,
      map_smul (B (b.val i)), smul_smul]
    refine H.eigen_action b D r ev e (w t) _ ?_
    intro k hk
    simp only [w, hk, smul_add, Complex.exp_add]
  have ca (t : ℝ) : H.dag (c (t : ℂ)) = c (-(t : ℂ)) := by
    change H.dag (H.spec b (w (t : ℂ))) = H.spec b (w (-(t : ℂ)))
    rw [H.dag_spec]
    apply congrArg (H.spec b)
    funext i
    have he : conj (r i) = -r i := by simp [r, neg_mul]
    change conj (Complex.exp ((t : ℂ) * r i)) = Complex.exp ((-(t : ℂ)) * r i)
    rw [neg_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, he, mul_neg]
  refine ⟨c,c0,dc,fun z w => (cm z w).symm,?_,?_⟩
  · intro z
    refine ⟨Set.range c,isPreconnected_range cc,?_,⟨0,c0⟩,⟨z,rfl⟩⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨cp t,c (-t),cp (-t),by rw [cm,add_neg_cancel,c0],ci t⟩
  · intro t
    unfold Herm.gram
    rw [ca,ci]

end Exponential


section Lift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma addLine (c : ℂ →+ Additive G) (x y : ℂ) :
    evalLine c (x+y) = evalLine c x * evalLine c y :=
  congrArg Additive.toMul (map_add c x y)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma zeroLine (c : ℂ →+ Additive G) : evalLine c 0 = 1 :=
  congrArg Additive.toMul (map_zero c)

omit [IsTopologicalGroup G] in
private lemma holomorphicLine (hm : HolMul E G) (d : ℂ →+ Additive G)
    (h : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (evalLine d) 0) :
    MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (evalLine d) := by
  intro z
  let shift : ℂ → ℂ := fun x => x-z
  have hz : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) shift z :=
    mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.sub_const _)
  have hh : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (evalLine d) (shift z) := by
    unfold shift
    rw [sub_self]; exact h
  have hc : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (fun _ : ℂ => evalLine d z) z :=
    mdifferentiableAt_const
  have he : evalLine d = (fun x : G × G => x.1 * x.2) ∘
      (fun x : ℂ => (evalLine d (x-z),evalLine d z)) := by
    funext x
    change _ = evalLine d (x-z) * evalLine d z
    rw [← addLine, sub_add_cancel]
  rw [he]
  have hr : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (evalLine d ∘ shift) z :=
    hh.comp z hz
  exact (hm _).comp z (hr.prodMk hc)


/-- Lift the germ through the sheet over the identity, then continue it
along both real axes. The real-time projection is recovered by the group law. -/
theorem liftLine (hm : HolMul E G)
    (F : G →* Op E) (B : E →L[ℂ] Op E)
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Op E) F)
    (hd : chartD E (Op E) F 1 = B) (hi : Function.Injective B)
    (hs : CoveringSheets F (identityAut B))
    (X : E) (c : ℂ → Op E) (c0 : c 0 = 1) (dc : HasDerivAt c (B X) 0)
    (cm : ∀ z w, c (z+w) = c z * c w) (ca : ∀ z, c z ∈ identityAut B) :
    ∃ d : ℂ →+ Additive G, Generates E G X d ∧ ∀ t : ℝ, F (evalLine d t) = c t := by
  have h1 : (1 : Op E) ∈ identityAut B := c0 ▸ ca 0
  obtain ⟨W,hW,hw,U,σ,sec,_⟩ := hs.2 1 h1
  obtain ⟨hU,ho,_,hσ,inv,left⟩ := sec 1 (map_one F)
  let f := σ 1 ∘ c
  have f0 : f 0 = 1 := by
    change σ 1 (c 0) = 1
    rw [c0, ← map_one F]
    exact (inv 1 hU).2
  have hσ' : MDifferentiableAt 𝓘(ℂ,Op E) 𝓘(ℂ,E) (σ 1) (c 0) := by
    rw [c0]
    exact hσ.mdifferentiableAt (by decide)
  have df : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f 0 :=
    hσ'.comp 0 (mdifferentiableAt_iff_differentiableAt.mpr dc.differentiableAt)
  have hh : F ∘ f =ᶠ[𝓝 0] c := by
    filter_upwards [dc.continuousAt (hW.mem_nhds (show c 0 ∈ W from c0.symm ▸ hw))] with z hz
    exact (left _ ⟨hz,ca z⟩).2
  have hc : Tendsto f (𝓝 0) (𝓝 1) := by simpa only [f0] using df.continuousAt.tendsto
  have hmul : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), f (p.1+p.2) = f p.1 * f p.2 := by
    have hfst := continuous_fst.tendsto ((0:ℂ),(0:ℂ))
    have hsnd := continuous_snd.tendsto ((0:ℂ),(0:ℂ))
    have hprod := (hc.comp hfst).mul (hc.comp hsnd)
    rw [one_mul] at hprod
    filter_upwards [hprod (ho.mem_nhds hU), hfst.eventually hh,hsnd.eventually hh] with p hp hx hy
    have e : F (f p.1 * f p.2) = c (p.1+p.2) := by
      rw [map_mul,cm,show F (f p.1) = _ from hx,show F (f p.2) = _ from hy]
    exact (congrArg (σ 1) e.symm).trans (inv _ hp).2
  obtain ⟨d,eq⟩ := extendComplex f f0 hmul
  have hg := (eq.fun_comp F).trans hh
  have hol := holomorphicLine hm d (df.congr_of_eventuallyEq eq)
  refine ⟨d,⟨hol,?_⟩,?_⟩
  · have hD : chartD ℂ (Op E) (F ∘ evalLine d) 0 = chartD ℂ (Op E) c 0 := by
      unfold chartD
      exact hg.mfderiv_eq
    have h := DFunLike.congr_fun hD 1
    unfold chartD at h
    rw [mfderiv_comp 0 (hf _) (hol 0),mfderiv_eq_fderiv,dc.hasFDerivAt.fderiv] at h
    change chartD E (Op E) F (evalLine d 0) (chartD ℂ E (evalLine d) 0 1) = (1 : ℂ) • B X at h
    rw [zeroLine,hd,one_smul] at h
    exact hi h
  · refine RealCenter.extendProperty _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 0).eventually hg
    · intro a b ha hb
      rw [Complex.ofReal_add,addLine,map_mul,cm,ha,hb]

end Lift


/-- Compact tangent spanning for any maximal compact of a connected
complex semisimple Lie group. The subgroup and its tangent vectors are
taken in the original group, with no exponential or compact form input. -/
theorem semisimpleCompactSpans (G : ComplexManifold) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (ss : SemisimpleAtIdentity G) (L : Subgroup G.carrier) (hL : IsMaximalCompact L) :
    CompactSpans G.model L := by
  let _ : IsTopologicalGroup G.carrier := {
    continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous
    continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous }
  let _ : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
  let _ : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  let _ : NormedSpace ℝ G.model := NormedSpace.restrictScalars ℝ ℂ G.model
  let _ : IsScalarTower ℝ ℂ G.model := ⟨fun r z x => by
    rw [Complex.real_smul]
    exact mul_smul (r : ℂ) z x⟩
  let _ : SMulCommClass ℝ ℂ G.model := ⟨fun r z x => smul_comm (r : ℂ) z x⟩
  let _ : SMulCommClass ℂ ℝ G.model := ⟨fun z r x => smul_comm z (r : ℂ) x⟩
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let _ : FiniteDimensional ℝ (Op G.model) := FiniteDimensional.trans ℝ ℂ (Op G.model)
  obtain ⟨F,B,hF,hf,hd,hcomm,U,u,g,hg⟩ := semisimpleMaximalCompact G ss L hL
  obtain ⟨F',B',hF',_,_,hd',_,_,hs,_,hi,_,_,_⟩ := adjointCovering G ss
  have feq : F' = F := by
    ext x : 1
    exact (hF' x).trans (hF x).symm
  subst F'
  have beq : B' = B := hd'.symm.trans hd
  rw [beq] at hi hs
  have hm : HolMul G.model G.carrier :=
    (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).mdifferentiable (by simp)
  have hc : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun y : G.carrier => MulAut.conj g y) := by
    intro x
    have hgx : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
        (fun y : G.carrier => g*y) x :=
      (hm (g,x)).comp x (mdifferentiableAt_const.prodMk (mdifferentiable_id x))
    change MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      ((fun p : G.carrier × G.carrier => p.1 * p.2) ∘
        (fun y : G.carrier => (g*y,g⁻¹))) x
    exact (hm (g*x,g⁻¹)).comp x (hgx.prodMk mdifferentiableAt_const)
  have mem (X : G.model) (hx : X ∈ U) : F g X ∈ subgroupLie G.model G.carrier L := by
    have deriv : IsDerivation B (B X) := by
      intro y z
      rw [hcomm X y]
      change _ = (B X (B y z) - B y (B X z)) + B y (B X z)
      rw [sub_add_cancel]
    have skew : u.metric.dag (B X) + B X = 0 := by
      rw [u.adjoint_inner hcomm, u.sigma_mem X hx,neg_add_cancel]
    obtain ⟨c,c0,dc,cm,ca,cu⟩ := derivationLine B u.metric (B X) deriv skew
    obtain ⟨d,⟨hol,vel⟩,hdc⟩ := liftLine hm F B hf hd hi hs X c c0 dc cm ca
    let e : ℂ →+ Additive G.carrier := (MulAut.conj g).toMonoidHom.toAdditive.comp d
    have he : evalLine e = (fun y => MulAut.conj g y) ∘ evalLine d := rfl
    refine ⟨e,⟨he.symm ▸ hc.comp hol,?_⟩,?_⟩
    · rw [he,hF,← vel]
      unfold chartD
      rw [mfderiv_comp 0 (hc _) (hol 0)]
      change chartD G.model G.model (fun y => MulAut.conj g y) (evalLine d 0)
        (chartD ℂ G.model (evalLine d) 0 1) = _
      rw [zeroLine]
      rfl
    · intro t
      apply (hg _).mpr
      change u.metric.gram (F (g⁻¹ * (g * evalLine d (t:ℂ) * g⁻¹) * g)) = 1
      rw [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, hdc]
      exact cu t
  intro Z
  obtain ⟨a,ha,b,hb,e⟩ := u.decompose (F g⁻¹ Z)
  refine ⟨F g b,mem _ hb,F g a,mem _ ha,?_⟩
  rw [add_comm,← map_smul,← map_add,← e]
  change (F g * F g⁻¹) Z = Z
  rw [← map_mul, mul_inv_cancel,map_one]
  rfl

end ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
end
