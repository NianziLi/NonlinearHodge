import NonlinearBKNMorphism.Analysis.ODE.SmoothLocalOdeEvolution
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter
open scoped ContDiff Topology NNReal
open NonlinearHodge.PaperGeometry NzLean.HolomorphicConnections
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
/-- The two derivatives are taken in complementary directions of the
space-time product. Only the field at the specified time must be
holomorphic, including when that time is an endpoint. -/
private lemma ode_variation {A : ℝ × F → F} {W : F → F} {t : ℝ} {x : F}
    (hA : ContDiffAt ℝ ∞ A (t,x)) (hW : DifferentiableAt ℂ W (A (t,x)))
    (he : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A (t,z) ∧
      HasDerivAt (fun s => A (s,z)) (W (A (t,z))) t) (v : F) :
    HasDerivAt (fun r => fderiv ℝ A (r,x) (0,v))
      (fderiv ℂ W (A (t,x)) (fderiv ℝ A (t,x) (0,v))) t := by
  let J := fderiv ℝ A
  let a : ℝ × F := (1,0)
  let b : ℝ × F := (0,v)
  have jac : DifferentiableAt ℝ J (t,x) :=
    (hA.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have sym : IsSymmSndFDerivAt ℝ A (t,x) :=
    hA.isSymmSndFDerivAt (by simp)
  have germ : (fun y => J (t,y) a) =ᶠ[𝓝 x] (fun y => W (A (t,y))) := by
    filter_upwards [he] with z hz
    have line : HasDerivAt (fun r => (r,z)) a t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
    exact (hz.1.hasFDerivAt.comp_hasDerivAt t line).unique hz.2
  have f_a : HasFDerivAt (fun q => J q a)
      ((ContinuousLinearMap.apply ℝ F a).comp (fderiv ℝ J (t,x))) (t,x) :=
    (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp (t,x) jac.hasFDerivAt
  have f_b : HasFDerivAt (fun q => J q b)
      ((ContinuousLinearMap.apply ℝ F b).comp (fderiv ℝ J (t,x))) (t,x) :=
    (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp (t,x) jac.hasFDerivAt
  have lk := hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
  have h₁ := f_a.comp x lk
  have h₂ := (hW.hasFDerivAt.restrictScalars ℝ).comp x
    ((hA.differentiableAt (by simp)).hasFDerivAt.comp x lk)
  have h₃ := h₁.fderiv.symm.trans (germ.fderiv_eq.trans h₂.fderiv)
  have h₄ := congrArg (fun L : F →L[ℝ] F => L v) h₃
  have line : HasDerivAt (fun r => (r,x)) a t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have dh := f_b.comp_hasDerivAt t line
  change HasDerivAt (fun r => J (r,x) b) (fderiv ℝ J (t,x) a b) t at dh
  have same : fderiv ℝ J (t,x) a b =
      fderiv ℂ W (A (t,x)) (J (t,x) b) := (sym.eq a b).trans h₄
  rw [same] at dh
  exact dh

omit [FiniteDimensional ℂ F] in
private lemma variation_unique {s t : ℝ} {f g : ℝ → F} {L : ℝ → F →L[ℝ] F}
    (hc : ContinuousOn L (uIcc s t))
    (hf : ∀ r ∈ uIcc s t, HasDerivAt f (L r (f r)) r)
    (hg : ∀ r ∈ uIcc s t, HasDerivAt g (L r (g r)) r)
    (h : f s = g s) : f t = g t := by
  obtain ⟨k,hk⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have hl (r : ℝ) (hr : r ∈ uIcc s t) : LipschitzOnWith k.toNNReal (L r) univ :=
    (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      ((hk r hr).trans (Real.le_coe_toNNReal _))).lipschitzOnWith
  have cf : ContinuousOn f (uIcc s t) :=
    fun r hr => (hf r hr).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (uIcc s t) :=
    fun r hr => (hg r hr).continuousAt.continuousWithinAt
  rcases le_total s t with hst|hts
  · rw [uIcc_of_le hst] at hl cf cg hf hg
    exact ODE_solution_unique_of_mem_Icc_right (v := fun r => L r) (s := fun _ => univ)
      (fun r hr => hl r (Ico_subset_Icc_self hr)) cf
      (fun r hr => (hf r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      cg (fun r hr => (hg r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      h (right_mem_Icc.mpr hst)
  · rw [uIcc_of_ge hts] at hl cf cg hf hg
    exact ODE_solution_unique_of_mem_Icc_left (v := fun r => L r) (s := fun _ => univ)
      (fun r hr => hl r (Ioc_subset_Icc_self hr)) cf
      (fun r hr => (hf r (Ioc_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      cg (fun r hr => (hg r (Ioc_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      h (left_mem_Icc.mpr hts)

omit [FiniteDimensional ℂ F] in
private lemma ode_holomorphic {s t : ℝ} {A : ℝ × F → F} {W : ℝ → F → F} {x : F}
    (hA : ∀ r ∈ uIcc s t, ContDiffAt ℝ ∞ A (r,x))
    (hW : ∀ r ∈ uIcc s t, ContDiffAt ℝ ∞ (Function.uncurry W) (r,A (r,x)))
    (hc : ∀ r ∈ uIcc s t, DifferentiableAt ℂ (W r) (A (r,x)))
    (he : ∀ r ∈ uIcc s t, ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A (r,z) ∧
      HasDerivAt (fun u => A (u,z)) (W r (A (r,z))) r)
    (h0 : ∀ᶠ z in 𝓝 x, A (s,z) = z) :
    DifferentiableAt ℂ (fun z => A (t,z)) x := by
  let L := fun r => fderiv ℝ (W r) (A (r,x))
  have cont : ContinuousOn L (uIcc s t) := by
    intro r hr
    have hg : ContDiffAt ℝ ∞ (fun u => A (u,x)) r :=
      (hA r hr).comp r (contDiffAt_id.prodMk contDiffAt_const)
    exact ((hW r hr).fderiv hg (by simp)).continuousAt.continuousWithinAt
  let D := fun v : F => fun r : ℝ => fderiv ℝ A (r,x) (0,v)
  have start (v : F) : D v s = v := by
    have e : (fun z => A (s,z)) =ᶠ[𝓝 x] id := h0
    have hd := ((hA s left_mem_uIcc).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
    exact congrArg (fun l : F →L[ℝ] F => l v)
      (hd.fderiv.symm.trans (e.fderiv_eq.trans (hasFDerivAt_id x).fderiv))
  have linear (r : ℝ) (hr : r ∈ uIcc s t) :
      L r = (fderiv ℂ (W r) (A (r,x))).restrictScalars ℝ :=
    ((hc r hr).hasFDerivAt.restrictScalars ℝ).fderiv
  have sol (v : F) (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (D v) (L r (D v r)) r := by
    rw [linear r hr]
    exact ode_variation (hA r hr) (hc r hr) (he r hr) v
  have hd := ((hA t right_mem_uIcc).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  refine differentiableAt_complex_of_real hd.differentiableAt ?_
  intro v
  have solI (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (Complex.I • D v) (L r ((Complex.I • D v) r)) r := by
    have h := (sol v r hr).const_smul Complex.I
    rw [linear r hr] at h ⊢
    change HasDerivAt _ (fderiv ℂ (W r) (A (r,x)) (Complex.I • D v r)) _
    rw [map_smul]
    exact h
  have hg : D (Complex.I • v) s = (Complex.I • D v) s := by
    rw [Pi.smul_apply, start, start]
  change fderiv ℝ (A ∘ Prod.mk t) x (Complex.I • v) = Complex.I • fderiv ℝ (A ∘ Prod.mk t) x v
  rw [hd.fderiv]
  exact variation_unique cont (sol (Complex.I • v)) solI hg

/-- Adjoin the parameter as a state variable with zero derivative.
Projecting the real evolution gives a jointly smooth local solution. -/
private lemma ode_parameter {D : Set (E × ℝ)} {O : Set F} (hD : IsOpen D) (hO : IsOpen O)
    (V : E → ℝ → F → F)
    (hs : ContDiffOn ℝ ∞ (fun p : (E × ℝ) × F => V p.1.1 p.1.2 p.2) (D ×ˢ O))
    {b : E} {r : ℝ} (hbr : (b,r) ∈ D) {x : F} (hx : x ∈ O) :
    ∃ (K : Set ℝ) (B : Set (E × F)) (A : ℝ → E → ℝ → F → F),
      IsOpen K ∧ Convex ℝ K ∧ r ∈ K ∧ IsOpen B ∧ (b,x) ∈ B ∧
      ∀ s ∈ K, ∀ t ∈ K, ∀ q : E, ∀ z : F, (q,z) ∈ B →
        A s q s z = z ∧ A s q t z ∈ O ∧
        HasDerivAt (fun u => A s q u z) (V q t (A s q t z)) t ∧
        ContDiffAt ℝ ∞ (fun p : (E × ℝ) × F => A s p.1.1 p.1.2 p.2) ((q,t),z) := by
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let P : ℝ × E × F → (E × ℝ) × F := fun p => ((p.2.1,p.1),p.2.2)
  let Ω := P ⁻¹' (D ×ˢ O)
  let W : ℝ × E × F → E × F := fun p => (0,V p.2.1 p.1 p.2.2)
  have hP : ContDiff ℝ ∞ P := (contDiff_snd.fst.prodMk contDiff_fst).prodMk contDiff_snd.snd
  have hΩ : IsOpen Ω := (hD.prod hO).preimage hP.continuous
  have hW : ContDiffOn ℝ ∞ W Ω := contDiffOn_const.prodMk
    (hs.comp hP.contDiffOn (fun _ h => h))
  obtain ⟨a,c,B,U,hr,hB,hbx,_,hU,sol⟩ :=
    smoothLocalOdeEvolution Ω hΩ W hW r (b,x) ⟨hbr,hx⟩
  let A := fun s q t z => (U (s,t,q,z)).2
  refine ⟨Ioo a c,B,A,isOpen_Ioo,convex_Ioo _ _,hr,hB,hbx,?_⟩
  intro s hs' t ht q z hz
  obtain ⟨h0,hsol,_⟩ := sol s hs' (q,z) hz
  let Q := fun u => (U (s,u,q,z)).1
  have hQ (u : ℝ) (hu : u ∈ Ioo a c) : HasDerivAt Q (0:E) u :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt u (hsol u hu).2
  have hqt : Q t = q := by
    calc
      Q t = Q s := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (𝕜 := ℝ) a c).isPreconnected
        (fun u hu => (hQ u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hQ u hu).deriv) ht hs'
      _ = q := congrArg Prod.fst h0
  refine ⟨congrArg Prod.snd h0,(hsol t ht).1.2,?_,?_⟩
  · have hd := (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t (hsol t ht).2
    change HasDerivAt (fun u => A s q u z) (V (Q t) t (A s q t z)) t at hd
    rwa [hqt] at hd
  · have h := hU.contDiffAt ((isOpen_Ioo.prod (isOpen_Ioo.prod hB)).mem_nhds
      (show (s,t,q,z) ∈ Ioo a c ×ˢ Ioo a c ×ˢ B from ⟨hs',ht,hz⟩))
    have hp : ContDiffAt ℝ ∞ (fun p : (E × ℝ) × F => (s,p.1.2,p.1.1,p.2)) ((q,t),z) :=
      contDiffAt_const.prodMk
        (contDiffAt_fst.snd.prodMk (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    exact (h.comp ((q,t),z) hp).snd

/-- Joint real smoothness and holomorphic dependence on the initial state.
The real equation is solved on an open time interval. The complex
linearity of the variational equation is only used between the two
chosen times, both of which may be endpoints of [0,1]. -/
theorem smoothHolomorphicOde
    {U : Set E} {D : Set (E × ℝ)} {O : Set F}
    (ho : IsOpen U) (hD : IsOpen D) (hsub : U ×ˢ Icc 0 1 ⊆ D) (hO : IsOpen O)
    (V : E → ℝ → F → F)
    (hs : ContDiffOn ℝ ∞ (fun p : (E × ℝ) × F => V p.1.1 p.1.2 p.2) (D ×ˢ O))
    (hh : ∀ b ∈ U, ∀ t ∈ Icc 0 1, ContDiffOn ℂ ∞ (V b t) O)
    {b : E} (hb : b ∈ U) {r : ℝ} (hr : r ∈ Icc 0 1) {x : F} (hx : x ∈ O) :
    ∃ (K : Set ℝ) (B : Set (E × F)) (A : ℝ → E → ℝ → F → F),
      IsOpen K ∧ Convex ℝ K ∧ r ∈ K ∧ IsOpen B ∧ (b,x) ∈ B ∧
      ∀ s ∈ K ∩ Icc 0 1, ∀ t ∈ K ∩ Icc 0 1, ∀ q : E, ∀ z : F,
        (q,z) ∈ B → q ∈ U →
        A s q s z = z ∧ A s q t z ∈ O ∧
        HasDerivAt (fun u => A s q u z) (V q t (A s q t z)) t ∧
        ContDiffAt ℝ ∞ (fun p : (E × ℝ) × F => A s p.1.1 p.1.2 p.2) ((q,t),z) ∧
        DifferentiableAt ℂ (A s q t) z := by
  obtain ⟨K,B,A,hK,hcv,hKr,hB,hbx,sol⟩ :=
    ode_parameter hD hO V hs (hsub (show (b,r) ∈ U ×ˢ Icc 0 1 from ⟨hb,hr⟩)) hx
  refine ⟨K,B ∩ (U ×ˢ univ),A,hK,hcv,hKr,hB.inter (ho.prod isOpen_univ),
    ⟨hbx,hb,mem_univ _⟩,?_⟩
  intro s hs' t ht q z hz hq
  have hi := sol s hs'.1 t ht.1 q z hz.1
  refine ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,?_⟩
  have hk : uIcc s t ⊆ K := hcv.ordConnected.uIcc_subset hs'.1 ht.1
  have hI : uIcc s t ⊆ Icc (0:ℝ) 1 := ordConnected_Icc.uIcc_subset hs'.2 ht.2
  let P := fun p : ℝ × F => A s q p.1 p.2
  have hP (u : ℝ) (hu : u ∈ uIcc s t) (w : F) (hw : (q,w) ∈ B) :
      ContDiffAt ℝ ∞ P (u,w) := by
    have he : ContDiffAt ℝ ∞ (fun p : ℝ × F => ((q,p.1),p.2)) (u,w) :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
    exact (sol s hs'.1 u (hk hu) q w hw).2.2.2.comp (u,w) he
  have hz' : ∀ᶠ w in 𝓝 z, (q,w) ∈ B :=
    (continuous_const.prodMk continuous_id).continuousAt (hB.mem_nhds hz.1)
  apply ode_holomorphic (s := s) (t := t) (A := P) (W := V q)
    (fun u hu => hP u hu z hz.1)
  · intro u hu
    have he : ContDiffAt ℝ ∞ (fun p : ℝ × F => ((q,p.1),p.2)) (u,P (u,z)) :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
    have hp : ((q,u),P (u,z)) ∈ D ×ˢ O :=
      ⟨hsub ⟨hq,hI hu⟩,(sol s hs'.1 u (hk hu) q z hz.1).2.1⟩
    exact (hs.contDiffAt ((hD.prod hO).mem_nhds hp)).comp (u,P (u,z)) he
  · intro u hu
    exact ((hh q hq u (hI hu)).contDiffAt
      (hO.mem_nhds (sol s hs'.1 u (hk hu) q z hz.1).2.1)).differentiableAt (by simp)
  · intro u hu
    filter_upwards [hz'] with w hw
    exact ⟨(hP u hu w hw).differentiableAt (by simp),
      (sol s hs'.1 u (hk hu) q w hw).2.2.1⟩
  · filter_upwards [hz'] with w hw
    exact (sol s hs'.1 s hs'.1 q w hw).1

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
