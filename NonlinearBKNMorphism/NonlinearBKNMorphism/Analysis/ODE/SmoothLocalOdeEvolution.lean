import NonlinearBKNMorphism.Analysis.ODE.SmoothSegmentPicardMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NzLean.HolomorphicConnections

open SegmentPicard

universe u

/- Nonlinear Riemann-Hilbert correspondence, proof of Lemma 3.15,
   near line 1315. This is the local real-coordinate smooth dependence
   result used for horizontal transport. The implicit equation uses the
   rescaled integral operator of SmoothSegmentPicardMap. We derive the
   required implicit function theorem from the smooth inverse theorem
   applied to the map that retains the parameters. -/

section Implicit

variable {X B : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private def equipInverse (L : X →L[ℝ] X) (R : X → X)
    (hc : Continuous R) (hl : ∀ x, R (L x) = x) (hr : ∀ x, L (R x) = x) :
    X ≃L[ℝ] X :=
  { toLinearEquiv :=
      { toFun := L
        invFun := R
        map_add' := fun x y => map_add L x y
        map_smul' := fun c x => map_smul L c x
        left_inv := hl
        right_inv := hr }
    continuous_toFun := L.continuous
    continuous_invFun := hc }

private theorem verticalIsId {f : X × B → B} {a : X} {b : B}
    (h : ContDiffAt ℝ ∞ f (a,b))
    (hv : HasFDerivAt (fun w : B => f (a,w)) (ContinuousLinearMap.id ℝ B) b) :
    (fderiv ℝ f (a,b)).comp (ContinuousLinearMap.inr ℝ X B) =
      ContinuousLinearMap.id ℝ B := by
  have hj : HasFDerivAt (fun w : B => (a,w)) (ContinuousLinearMap.inr ℝ X B) b := by
    have he : (fun w : B => (a,w)) =
        (fun w : B => (a,(0 : B)) + ContinuousLinearMap.inr ℝ X B w) := by
      funext w
      change (a,w) = (a + (0 : X),(0 : B) + w)
      rw [add_zero,zero_add]
    rw [he]
    exact (ContinuousLinearMap.inr ℝ X B).hasFDerivAt.const_add _
  have df : HasFDerivAt f (fderiv ℝ f (a,b)) (a,b) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  exact (df.comp b hj).unique hv

-- The derivative of (x,w) ↦ (x,f(x,w)) is block triangular.
private theorem blockIsEquiv (L : X × B →L[ℝ] B)
    (hi : ∃ e : B ≃L[ℝ] B,
      L.comp (ContinuousLinearMap.inr ℝ X B) = (e : B →L[ℝ] B)) :
    ∃ A : (X × B) ≃L[ℝ] (X × B),
      (ContinuousLinearMap.fst ℝ X B).prod L = (A : (X × B) →L[ℝ] (X × B)) := by
  obtain ⟨e,he⟩ := hi
  let M := (ContinuousLinearMap.fst ℝ X B).prod L
  let N : X × B → X × B := fun p => (p.1,e.symm (p.2 - L (p.1,0)))
  have hsplit (x : X) (y : B) : L (x,y) = L (x,0) + e y := by
    have hy : L (0,y) = e y := DFunLike.congr_fun he y
    calc
      L (x,y) = L ((x,(0 : B)) + ((0 : X),y)) := by
        change L (x,y) = L (x + 0,0 + y)
        rw [add_zero,zero_add]
      _ = L (x,0) + e y := by rw [map_add,hy]
  have hc : Continuous N := by
    have h0 : Continuous (fun p : X × B => (p.1,(0 : B))) :=
      continuous_fst.prodMk continuous_const
    have hd : Continuous (fun p : X × B => p.2 - L (p.1,0)) :=
      continuous_snd.sub (L.continuous.comp h0)
    exact continuous_fst.prodMk (e.symm.continuous.comp hd)
  have hl : ∀ p, N (M p) = p := by
    rintro ⟨x,y⟩
    change (x,e.symm (L (x,y) - L (x,0))) = (x,y)
    have h : L (x,y) - L (x,0) = e y :=
      sub_eq_iff_eq_add.mpr ((hsplit x y).trans (add_comm _ _))
    rw [h,e.symm_apply_apply]
  have hr : ∀ p, M (N p) = p := by
    rintro ⟨x,y⟩
    change (x,L (x,e.symm (y - L (x,0)))) = (x,y)
    rw [hsplit x (e.symm (y - L (x,0))),e.apply_symm_apply,
      add_comm (L (x,0)),sub_add_cancel]
  exact ⟨equipInverse M N hc hl hr,rfl⟩

variable [CompleteSpace X] [CompleteSpace B]

private theorem inverseGerm {H : X → X} {p z : X}
    (h : ContDiffAt ℝ ∞ H p) (hz : H p = z) (A : X ≃L[ℝ] X)
    (hd : HasFDerivAt H (A : X →L[ℝ] X) p) :
    ∃ k : X → X, k z = p ∧ ContDiffAt ℝ ∞ k z ∧
      (∀ᶠ y in 𝓝 z, H (k y) = y) ∧
      (∀ᶠ x in 𝓝 p, k (H x) = x) := by
  subst z
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hs := h.hasStrictFDerivAt hd hn
  exact ⟨h.localInverse hd hn,h.localInverse_apply_image hd hn,
    h.to_localInverse hd hn,hs.eventually_right_inverse,hs.eventually_left_inverse⟩

private theorem implicitGerm {f : X × B → B} {a : X} {b : B}
    (h : ContDiffAt ℝ ∞ f (a,b)) (hz : f (a,b) = 0)
    (hi : ∃ e : B ≃L[ℝ] B,
      (fderiv ℝ f (a,b)).comp (ContinuousLinearMap.inr ℝ X B) = (e : B →L[ℝ] B)) :
    ∃ g : X → B, g a = b ∧ ContDiffAt ℝ ∞ g a ∧
      (∀ᶠ x in 𝓝 a, f (x,g x) = 0) ∧
      (∀ᶠ z in 𝓝 (a,b), f z = 0 → g z.1 = z.2) := by
  let H : X × B → X × B := fun p => (p.1,f p)
  have hc : ContDiffAt ℝ ∞ H (a,b) := contDiffAt_fst.prodMk h
  have h0 : H (a,b) = (a,(0 : B)) := Prod.ext rfl hz
  obtain ⟨A,hA⟩ := blockIsEquiv (fderiv ℝ f (a,b)) hi
  have hd : HasFDerivAt H (A : (X × B) →L[ℝ] (X × B)) (a,b) := by
    rw [← hA]
    have hfst : HasFDerivAt (fun p : X × B => p.1)
        (ContinuousLinearMap.fst ℝ X B) (a,b) :=
      (ContinuousLinearMap.fst ℝ X B).hasFDerivAt
    exact hfst.prodMk (h.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨k,hk,hkc,hr,hl⟩ := inverseGerm hc h0 A hd
  let i : X → X × B := fun x => (x,0)
  let g : X → B := fun x => (k (i x)).2
  have hci : ContDiffAt ℝ ∞ i a := by
    unfold i
    fun_prop
  refine ⟨g,?_,?_,?_,?_⟩
  · exact congrArg Prod.snd hk
  · have hki : ContDiffAt ℝ ∞ (fun x => k (i x)) a := hkc.comp a hci
    have hp : ContDiffAt ℝ ∞ (fun z : X × B => z.2) (k (i a)) := contDiffAt_snd
    exact hp.comp a hki
  · have ht : Tendsto i (𝓝 a) (𝓝 (a,0)) := hci.continuousAt
    filter_upwards [ht.eventually hr] with x hx
    have h1 : (k (i x)).1 = x := congrArg Prod.fst hx
    have h2 : f (k (i x)) = 0 := congrArg Prod.snd hx
    have hpair : (x,g x) = k (i x) := Prod.ext h1.symm rfl
    exact (congrArg f hpair).trans h2
  · filter_upwards [hl] with z hz'
    intro hfz
    have he : H z = i z.1 := Prod.ext rfl hfz
    rw [he] at hz'
    exact congrArg Prod.snd hz'

-- Solve L ∘ R = id near the identity. Applying the construction again to R
-- supplies its right inverse and proves that R is also a left inverse.
private theorem invertibleNearId :
    ∀ᶠ L in 𝓝 (ContinuousLinearMap.id ℝ B),
      ∃ e : B ≃L[ℝ] B, L = (e : B →L[ℝ] B) := by
  let I := ContinuousLinearMap.id ℝ B
  let m : (B →L[ℝ] B) × (B →L[ℝ] B) → (B →L[ℝ] B) :=
    fun p => p.1.comp p.2 - I
  have hm : ContDiffAt ℝ ∞ m (I,I) := by
    have h1 : ContDiffAt ℝ ∞
        (fun p : (B →L[ℝ] B) × (B →L[ℝ] B) => p.1) (I,I) := contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞
        (fun p : (B →L[ℝ] B) × (B →L[ℝ] B) => p.2) (I,I) := contDiffAt_snd
    exact (h1.clm_comp h2).sub (contDiffAt_const (c := I))
  have hv : HasFDerivAt (fun R : B →L[ℝ] B => m (I,R))
      (ContinuousLinearMap.id ℝ (B →L[ℝ] B)) I := by
    have h : HasFDerivAt (fun R : B →L[ℝ] B => R)
        (ContinuousLinearMap.id ℝ (B →L[ℝ] B)) I :=
      (ContinuousLinearMap.id ℝ (B →L[ℝ] B)).hasFDerivAt
    exact h.sub_const I
  have hz : m (I,I) = 0 := sub_self I
  obtain ⟨g,hg,hgc,hgr,_⟩ := implicitGerm hm hz
    ⟨ContinuousLinearEquiv.refl ℝ (B →L[ℝ] B),verticalIsId hm hv⟩
  have hr : ∀ᶠ L in 𝓝 I, L.comp (g L) = I :=
    hgr.mono fun _ h => sub_eq_zero.mp h
  have ht : Tendsto g (𝓝 I) (𝓝 I) := by
    have h : Tendsto g (𝓝 I) (𝓝 (g I)) := hgc.continuousAt
    rwa [hg] at h
  filter_upwards [hr,ht.eventually hr] with L h k
  have hright (x : B) : L (g L x) = x := DFunLike.congr_fun h x
  have hk (x : B) : g L (g (g L) x) = x := DFunLike.congr_fun k x
  have hleft (x : B) : g L (L x) = x := by
    have he : L x = g (g L) x := calc
      L x = L (g L (g (g L) x)) := congrArg L (hk x).symm
      _ = g (g L) x := hright _
    rw [he]
    exact hk x
  exact ⟨equipInverse L (g L) (g L).continuous hleft hright,rfl⟩

-- Apply the inverse theorem again at nearby graph points to obtain one
-- neighborhood on which the branch is smooth to every order.
private theorem implicitOnOpen {D : Set (X × B)} {f : X × B → B} {a : X} {b : B}
    (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (hp : (a,b) ∈ D)
    (hz : f (a,b) = 0)
    (hv : HasFDerivAt (fun w : B => f (a,w)) (ContinuousLinearMap.id ℝ B) b) :
    ∃ g : X → B, ∀ᶠ x in 𝓝 a,
      (x,g x) ∈ D ∧ f (x,g x) = 0 ∧ ContDiffAt ℝ ∞ g x ∧
        (∀ᶠ z in 𝓝 (x,g x), f z = 0 → g z.1 = z.2) := by
  have h := hf.contDiffAt (hD.mem_nhds hp)
  have he := verticalIsId h hv
  obtain ⟨g,hg,hgc,hfix,hunique⟩ := implicitGerm h hz
    ⟨ContinuousLinearEquiv.refl ℝ B,he⟩
  have hc : ContinuousAt (fderiv ℝ f) (a,b) := h.continuousAt_fderiv (by simp)
  have ht : Tendsto (fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ X B))
      (𝓝 (a,b)) (𝓝 (ContinuousLinearMap.id ℝ B)) := by
    rw [← he]
    have hk : ContinuousAt (fun _ : X × B => ContinuousLinearMap.inr ℝ X B) (a,b) :=
      continuousAt_const
    exact hc.clm_comp hk
  have hinv := ht.eventually (invertibleNearId (B := B))
  have hgraph : Tendsto (fun x => (x,g x)) (𝓝 a) (𝓝 (a,b)) := by
    rw [← hg]
    exact continuousAt_id.prodMk hgc.continuousAt
  have hmem : ∀ᶠ z in 𝓝 (a,b), z ∈ D := hD.mem_nhds hp
  have hlocal : ∀ᶠ p in 𝓝 (a,b), ∀ᶠ z in 𝓝 p, f z = 0 → g z.1 = z.2 :=
    eventually_eventually_nhds.mpr hunique
  refine ⟨g,?_⟩
  filter_upwards [hfix,hgraph.eventually hmem,hgraph.eventually hinv,
    hgraph.eventually hlocal] with x hx hm hix hu
  refine ⟨hm,hx,?_,hu⟩
  obtain ⟨k,hk,hkc,hkf,_⟩ := implicitGerm (hf.contDiffAt (hD.mem_nhds hm)) hx hix
  have htk : Tendsto (fun t => (t,k t)) (𝓝 x) (𝓝 (x,g x)) := by
    rw [← hk]
    exact continuousAt_id.prodMk hkc.continuousAt
  apply hkc.congr_of_eventuallyEq
  filter_upwards [htk.eventually hu,hkf] with t ht' he'
  exact ht' he'

end Implicit

private abbrev OdeParams (E : Type u) := ℝ × ℝ × E

private def initialTime : Time := ⟨0,le_rfl,zero_le_one⟩

private def finalTime : Time := ⟨1,zero_le_one,le_rfl⟩

private theorem endAffine (s t : ℝ) : s + finalTime.val * (t-s) = t := by
  change s + 1 * (t-s) = t
  rw [one_mul,add_comm,sub_add_cancel]

private def timesProduct (r q : Time) : Time :=
  ⟨r.val * q.val,mul_nonneg r.property.1 q.property.1,by
    have h := mul_le_mul_of_nonneg_left q.property.2 r.property.1
    rw [mul_one] at h
    exact h.trans r.property.2⟩

private theorem timeClipFacts : Continuous clipTime ∧ ∀ q : Time, clipTime q.val = q := by
  constructor
  · have h : Continuous (fun x : ℝ => (clipTime x).val) := by
      simp only [clipTime]
      fun_prop
    exact h.subtype_mk (fun x => (clipTime x).property)
  · intro q
    apply Subtype.ext
    have h0 : 0 ≤ q.val := q.property.1
    have h1 : q.val ≤ 1 := q.property.2
    simp [clipTime,min_eq_left h1,max_eq_right h0]

private theorem clippedPrefix {q : Time} {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) q.val) :
    (clipTime x).val = x := by
  rw [uIcc_of_le q.property.1] at hx
  exact congrArg (fun r : Time => r.val)
    (timeClipFacts.2 ⟨x,hx.1,hx.2.trans q.property.2⟩)

private theorem betweenTimes {a b s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (q : Time) : s + q.val * (t-s) ∈ Ioo a b := by
  have he : s + (t-s) = t := by rw [add_comm,sub_add_cancel]
  rcases le_total s t with h | h
  · have h0 := mul_nonneg q.property.1 (sub_nonneg.mpr h)
    have h1 : q.val * (t-s) ≤ t-s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right q.property.2 (sub_nonneg.mpr h)
    have hu : s + q.val * (t-s) ≤ t := calc
      _ ≤ s + (t-s) := add_le_add le_rfl h1
      _ = t := he
    exact ⟨lt_of_lt_of_le hs.1 (le_add_of_nonneg_right h0),lt_of_le_of_lt hu ht.2⟩
  · have h0 := mul_nonpos_of_nonneg_of_nonpos q.property.1 (sub_nonpos.mpr h)
    have h1 : t-s ≤ q.val * (t-s) := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right q.property.2 (sub_nonpos.mpr h)
    have hl : t ≤ s + q.val * (t-s) := calc
      t = s + (t-s) := he.symm
      _ ≤ _ := add_le_add le_rfl h1
    exact ⟨lt_of_lt_of_le ht.1 hl,lt_of_le_of_lt (add_le_of_nonpos_right h0) hs.2⟩

private theorem affineDerivative (s d x : ℝ) :
    HasDerivAt (fun r : ℝ => s + r*d) d x := by
  simpa only [one_mul] using ((hasDerivAt_id' x).mul_const d).const_add s

private theorem continuousAtAlong {A : Type*} {B : Type*} {D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {p : A → B} (hp : Continuous p) (f : B → D) (x : A)
    (h : ContinuousAt f (p x)) : ContinuousAt (fun y => f (p y)) x :=
  h.comp hp.continuousAt

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def assembleArgs (p : OdeParams E × C(Time,E)) : ℝ × ℝ × E × C(Time,E) :=
  (p.1.1,p.1.2.1,p.1.2.2,p.2)

private def pathResidual (F : ℝ × E → E) (p : OdeParams E × C(Time,E)) : C(Time,E) :=
  p.2 - rescaledPicard F (assembleArgs p)

private def BranchAt (Ω : Set (ℝ × E)) (F : ℝ × E → E)
    (W : OdeParams E → C(Time,E)) (p : OdeParams E) : Prop :=
  assembleArgs (p,W p) ∈ picardDomain Ω ∧ pathResidual F (p,W p) = 0 ∧
    ContDiffAt ℝ ∞ W p ∧
    (∀ᶠ z in 𝓝 (p,W p), pathResidual F z = 0 → W z.1 = z.2)

private def clippedField (F : ℝ × E → E) (s t : ℝ) (v : C(Time,E)) (x : ℝ) : E :=
  F (s + (clipTime x).val * (t-s),v (clipTime x))

section Paths

variable {Ω : Set (ℝ × E)} {F : ℝ × E → E} {W : OdeParams E → C(Time,E)}

private theorem localPathFamily (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s₀ : ℝ} {y₀ : E} (h₀ : (s₀,y₀) ∈ Ω) :
    ∃ W : OdeParams E → C(Time,E), ∀ᶠ p in 𝓝 (s₀,s₀,y₀), BranchAt Ω F W p := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hop,hP,hrep,hvert⟩ := smoothSegmentPicardMap Ω hΩ F hF
  let a : OdeParams E := (s₀,s₀,y₀)
  let c : C(Time,E) := ContinuousMap.const Time y₀
  have hc : (s₀,s₀,y₀,c) ∈ picardDomain Ω := by
    intro q
    change (s₀ + q.val * (s₀-s₀),y₀) ∈ Ω
    simpa only [sub_self,mul_zero,add_zero] using h₀
  let D : Set (OdeParams E × C(Time,E)) := assembleArgs ⁻¹' picardDomain Ω
  have ha : ContDiff ℝ ∞ (assembleArgs (E := E)) := by
    unfold assembleArgs
    fun_prop
  have hD : IsOpen D := hop.preimage ha.continuous
  have hd : ContDiffOn ℝ ∞ (pathResidual F) D := by
    intro p hp
    have hm : assembleArgs p ∈ picardDomain Ω := hp
    have hpc := hP.contDiffAt (hop.mem_nhds hm)
    have hs : ContDiffAt ℝ ∞ (fun z : OdeParams E × C(Time,E) => z.2) p :=
      contDiffAt_snd
    exact (hs.sub (hpc.comp p ha.contDiffAt)).contDiffWithinAt
  have hz : pathResidual F (a,c) = 0 := by
    change c - rescaledPicard F (s₀,s₀,y₀,c) = 0
    apply sub_eq_zero.mpr
    apply ContinuousMap.ext
    intro q
    change y₀ = rescaledPicard F (s₀,s₀,y₀,c) q
    rw [hrep s₀ s₀ y₀ c hc q,sub_self,zero_smul,add_zero]
  have hv : HasFDerivAt (fun v : C(Time,E) => pathResidual F (a,v))
      (ContinuousLinearMap.id ℝ C(Time,E)) c := by
    have hi : HasFDerivAt (fun v : C(Time,E) => v) (ContinuousLinearMap.id ℝ C(Time,E)) c :=
      (ContinuousLinearMap.id ℝ C(Time,E)).hasFDerivAt
    have d := hi.sub (hvert s₀ s₀ y₀ c hc rfl).1
    rw [sub_zero] at d
    exact d
  exact implicitOnOpen hD hd (show (a,c) ∈ D from hc) hz hv

private theorem diagonalValue (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s : ℝ} {y : E} (h : BranchAt Ω F W (s,s,y)) (q : Time) :
    W (s,s,y) q = y := by
  have he : W (s,s,y) = rescaledPicard F (s,s,y,W (s,s,y)) := sub_eq_zero.mp h.2.1
  calc
    W (s,s,y) q = rescaledPicard F (s,s,y,W (s,s,y)) q := DFunLike.congr_fun he q
    _ = y := by
      rw [(smoothSegmentPicardMap Ω hΩ F hF).2.2.1 s s y (W (s,s,y)) h.1 q,
        sub_self,zero_smul,add_zero]

private theorem terminalGraph {s t : ℝ} {y : E} (h : BranchAt Ω F W (s,t,y)) :
    (t,W (s,t,y) finalTime) ∈ Ω := by
  have hm : (s + finalTime.val * (t-s),W (s,t,y) finalTime) ∈ Ω := h.1 finalTime
  rwa [endAffine s t] at hm

-- Evaluation at 1 is bounded linear on the continuous path space.
omit [FiniteDimensional ℝ E] in
private theorem smoothEndpoint {p : OdeParams E} (h : ContDiffAt ℝ ∞ W p) :
    ContDiffAt ℝ ∞ (fun a => W a finalTime) p := by
  let ev : C(Time,E) →ₗ[ℝ] E :=
    { toFun := fun v => v finalTime
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : ∀ v : C(Time,E), ‖ev v‖ ≤ (1 : ℝ) * ‖v‖ := by
    intro v
    rw [one_mul]
    exact v.norm_coe_le_norm finalTime
  let L : C(Time,E) →L[ℝ] E := ev.mkContinuous 1 hb
  have hl : ContDiff ℝ ∞ L := L.contDiff
  exact hl.contDiffAt.comp p h

-- Clipping both components gives a continuous extension of the integrand
-- to the real line without changing any normalized prefix integral.
private theorem clippedFormula (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s t : ℝ} {y : E} {v : C(Time,E)} (hd : (s,t,y,v) ∈ picardDomain Ω) :
    Continuous (clippedField F s t v) ∧
    ∀ q : Time, rescaledPicard F (s,t,y,v) q =
      y + (t-s) • ∫ x in (0 : ℝ)..q.val, clippedField F s t v x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := timeClipFacts.1
  have hcurve : Continuous (fun x : ℝ =>
      (s + (clipTime x).val * (t-s),v (clipTime x))) :=
    (continuous_const.add ((continuous_subtype_val.comp hc).mul continuous_const)).prodMk
      (v.continuous.comp hc)
  constructor
  · rw [continuous_iff_continuousAt]
    intro x
    have hf : ContinuousAt F (s + (clipTime x).val * (t-s),v (clipTime x)) :=
      hF.continuousOn.continuousAt (hΩ.mem_nhds (hd (clipTime x)))
    exact continuousAtAlong hcurve F x hf
  · intro q
    have hi : (∫ x in (0 : ℝ)..q.val, F (s + x * (t-s),v (clipTime x))) =
        ∫ x in (0 : ℝ)..q.val, clippedField F s t v x := by
      apply intervalIntegral.integral_congr
      intro x hx
      unfold clippedField
      rw [clippedPrefix (q := q) hx]
    rw [(smoothSegmentPicardMap Ω hΩ F hF).2.2.1 s t y v hd q,hi]

private theorem fixedFromDerivative (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s t : ℝ} {y : E} {v : C(Time,E)} (hd : (s,t,y,v) ∈ picardDomain Ω)
    (z : ℝ → E) (hv : ∀ q : Time, v q = z q.val) (h0 : z 0 = y)
    (hz : ∀ q : Time, HasDerivAt z ((t-s) • F (s + q.val * (t-s),v q)) q.val) :
    pathResidual F ((s,t,y),v) = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hc,hrep⟩ := clippedFormula hΩ hF hd
  change v - rescaledPicard F (s,t,y,v) = 0
  apply sub_eq_zero.mpr
  apply ContinuousMap.ext
  intro q
  have hd' : ∀ x ∈ uIcc (0 : ℝ) q.val,
      HasDerivAt z ((t-s) • clippedField F s t v x) x := by
    intro x hx
    have d : HasDerivAt z ((t-s) • clippedField F s t v x) (clipTime x).val :=
      hz (clipTime x)
    rwa [clippedPrefix (q := q) hx] at d
  have hc' : Continuous (fun x : ℝ => (t-s) • clippedField F s t v x) :=
    continuous_const.smul hc
  have hi : (∫ x in (0 : ℝ)..q.val, (t-s) • clippedField F s t v x) =
      z q.val - z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hc'.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul,h0] at hi
  rw [hv q,hrep q,hi,add_comm y,sub_add_cancel]

-- The signed factor t-s handles both orientations. The extended primitive
-- has an ambient derivative even at the endpoints of the unit interval.
private theorem normalizedPath (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s t : ℝ} {y : E} (h : BranchAt Ω F W (s,t,y)) :
    ∃ z : ℝ → E, z 0 = y ∧
      (∀ q : Time, (s + q.val * (t-s),z q.val) ∈ Ω) ∧
      (∀ q : Time, HasDerivAt z ((t-s) • F (s + q.val * (t-s),z q.val)) q.val) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let v := W (s,t,y)
  have hd : (s,t,y,v) ∈ picardDomain Ω := h.1
  have hv : v = rescaledPicard F (s,t,y,v) := sub_eq_zero.mp h.2.1
  obtain ⟨hc,hrep⟩ := clippedFormula hΩ hF hd
  let z : ℝ → E := fun r => y + (t-s) • ∫ x in (0 : ℝ)..r, clippedField F s t v x
  have he (q : Time) : z q.val = v q :=
    (hrep q).symm.trans (DFunLike.congr_fun hv q).symm
  refine ⟨z,?_,?_,?_⟩
  · simp [z]
  · intro q
    rw [he q]
    exact hd q
  · intro q
    have hi : HasDerivAt (fun r : ℝ => ∫ x in (0 : ℝ)..r, clippedField F s t v x)
        (clippedField F s t v q.val) q.val :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have d : HasDerivAt z ((t-s) • clippedField F s t v q.val) q.val :=
      (hi.const_smul (t-s)).const_add y
    unfold clippedField at d
    rw [timeClipFacts.2 q] at d
    rw [he q]
    exact d

-- Restriction to a shorter segment is again a Picard fixed point.
private theorem shortenedFixed (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s t : ℝ} {y : E} (z : ℝ → E) (h0 : z 0 = y)
    (hm : ∀ q : Time, (s + q.val * (t-s),z q.val) ∈ Ω)
    (hd : ∀ q : Time, HasDerivAt z ((t-s) • F (s + q.val * (t-s),z q.val)) q.val)
    (q : Time) (v : C(Time,E)) (hv : ∀ r : Time, v r = z (r.val * q.val)) :
    pathResidual F ((s,s + q.val * (t-s),y),v) = 0 := by
  have hdiff : s + q.val * (t-s) - s = q.val * (t-s) :=
    sub_eq_iff_eq_add.mpr (add_comm _ _)
  have step (r : Time) : s + r.val * (s + q.val * (t-s) - s) =
      s + (timesProduct r q).val * (t-s) := by
    change s + r.val * (s + q.val * (t-s) - s) = s + r.val * q.val * (t-s)
    rw [hdiff,mul_assoc]
  have hdom : (s,s + q.val * (t-s),y,v) ∈ picardDomain Ω := by
    intro r
    change (s + r.val * (s + q.val * (t-s) - s),v r) ∈ Ω
    rw [step r,hv r]
    exact hm (timesProduct r q)
  refine fixedFromDerivative hΩ hF hdom (fun x => z (x * q.val)) hv ?_ ?_
  · simpa only [zero_mul] using h0
  · intro r
    have hmul : HasDerivAt (fun x : ℝ => x * q.val) q.val r.val := by
      simpa only [one_mul] using (hasDerivAt_id' r.val).mul_const q.val
    have d : HasDerivAt (fun x : ℝ => z (x * q.val))
        (q.val • ((t-s) • F (s + (timesProduct r q).val * (t-s),
          z (timesProduct r q).val))) r.val :=
      (hd (timesProduct r q)).scomp r.val hmul
    rw [smul_smul] at d
    rw [step r,hv r,hdiff]
    exact d

-- Local implicit uniqueness makes equality of the path families open.
-- Continuity makes it closed, so connectedness continues equality from 0.
private theorem continuePaths (p : Time → OdeParams E) (v : Time → C(Time,E))
    (hp : Continuous p) (hv : Continuous v)
    (hg : ∀ q, BranchAt Ω F W (p q))
    (hf : ∀ q, pathResidual F (p q,v q) = 0)
    (h0 : W (p initialTime) = v initialTime) : ∀ q, W (p q) = v q := by
  classical
  let S : Set Time := {q | W (p q) = v q}
  have hc : Continuous (fun q => W (p q)) := by
    rw [continuous_iff_continuousAt]
    intro q
    exact continuousAtAlong hp W q (hg q).2.2.1.continuousAt
  have hclosed : IsClosed S := isClosed_eq hc hv
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    change W (p q) = v q at hq
    have hu : ∀ᶠ z in 𝓝 (p q,W (p q)), pathResidual F z = 0 → W z.1 = z.2 :=
      (hg q).2.2.2
    rw [hq] at hu
    have ht : Tendsto (fun r => (p r,v r)) (𝓝 q) (𝓝 (p q,v q)) :=
      (hp.prodMk hv).continuousAt
    have he : ∀ᶠ r in 𝓝 q, W (p r) = v r :=
      (ht.eventually hu).mono fun r h => h (hf r)
    exact he
  let _ : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp
    (show IsPreconnected (Icc (0 : ℝ) 1) from isPreconnected_Icc)
  have hpre : IsPreconnected (univ : Set Time) := isPreconnected_univ
  intro q
  by_contra hn
  have hcover : (univ : Set Time) ⊆ S ∪ Sᶜ := fun r _ => Classical.em (r ∈ S)
  obtain ⟨r,_,hr,hr'⟩ := hpre S Sᶜ hopen hclosed.isOpen_compl hcover
    ⟨initialTime,mem_univ _,h0⟩ ⟨q,mem_univ _,hn⟩
  exact hr' hr

private theorem agreeOnSegment (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s t : ℝ} {y : E} (hb : BranchAt Ω F W (s,s,y))
    (hg : ∀ q : Time, BranchAt Ω F W (s,s + q.val * (t-s),y))
    (z : ℝ → E) (h0 : z 0 = y)
    (hm : ∀ q : Time, (s + q.val * (t-s),z q.val) ∈ Ω)
    (hd : ∀ q : Time, HasDerivAt z ((t-s) • F (s + q.val * (t-s),z q.val)) q.val) :
    ∀ q : Time, W (s,s + q.val * (t-s),y) finalTime = z q.val := by
  let p : Time → OdeParams E := fun q => (s,s + q.val * (t-s),y)
  have hp : Continuous p := by
    unfold p
    fun_prop
  have hc : Continuous (fun x : Time × Time => z (x.2.val * x.1.val)) := by
    have hmul : Continuous (fun x : Time × Time => x.2.val * x.1.val) :=
      (continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAtAlong hmul z x (hd (timesProduct x.2 x.1)).continuousAt
  let c : C(Time × Time,E) := ⟨fun x => z (x.2.val * x.1.val),hc⟩
  let v : Time → C(Time,E) := fun q => c.curry q
  have hv : Continuous v := c.curry.continuous
  have hf (q : Time) : pathResidual F (p q,v q) = 0 :=
    shortenedFixed hΩ hF z h0 hm hd q (v q) (fun _ => rfl)
  have hi : W (p initialTime) = v initialTime := by
    apply ContinuousMap.ext
    intro r
    change W (s,s + (0 : ℝ) * (t-s),y) r = z (r.val * 0)
    rw [zero_mul,add_zero,mul_zero,h0]
    exact diagonalValue hΩ hF hb r
  have he := continuePaths p v hp hv hg hf hi
  intro q
  change W (p q) finalTime = z q.val
  rw [he q]
  change z ((1 : ℝ) * q.val) = z q.val
  rw [one_mul]

-- The smooth endpoint map has an ambient derivative. Agreement with the
-- normalized path determines it at all segment points, including endpoints.
omit [FiniteDimensional ℝ E] in
private theorem unscaleDerivative {s t : ℝ} (u z : ℝ → E) (hne : t ≠ s)
    (he : ∀ q : Time, u (s + q.val * (t-s)) = z q.val)
    (hd : ∀ q : Time, HasDerivAt z ((t-s) • F (s + q.val * (t-s),z q.val)) q.val)
    (q : Time) (hu : DifferentiableAt ℝ u (s + q.val * (t-s))) :
    HasDerivAt u (F (s + q.val * (t-s),u (s + q.val * (t-s))))
      (s + q.val * (t-s)) := by
  have h1 : HasDerivWithinAt (fun x : ℝ => u (s + x * (t-s)))
      ((t-s) • deriv u (s + q.val * (t-s))) (Icc (0 : ℝ) 1) q.val :=
    (hu.hasDerivAt.scomp q.val (affineDerivative s (t-s) q.val)).hasDerivWithinAt
  have h2z : HasDerivWithinAt z ((t-s) • F (s + q.val * (t-s),z q.val))
      (Icc (0 : ℝ) 1) q.val := (hd q).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun x : ℝ => u (s + x * (t-s)))
      ((t-s) • F (s + q.val * (t-s),z q.val)) (Icc (0 : ℝ) 1) q.val := by
    apply h2z.congr
    · intro x hx
      exact he ⟨x,hx⟩
    · exact he q
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hq := hI q.val q.property
  have d := (h1.derivWithin hq).symm.trans (h2.derivWithin hq)
  have dc := congrArg (fun v : E => (t-s)⁻¹ • v) d
  have de : deriv u (s + q.val * (t-s)) = F (s + q.val * (t-s),z q.val) := by
    simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul] using dc
  rw [← he q] at de
  rw [← de]
  exact hu.hasDerivAt

private theorem derivativeAlongSegment (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {s t : ℝ} {y : E} (hb : BranchAt Ω F W (s,s,y))
    (ht : BranchAt Ω F W (s,t,y))
    (hg : ∀ q : Time, BranchAt Ω F W (s,s + q.val * (t-s),y))
    (hne : t ≠ s) (q : Time) :
    HasDerivAt (fun r : ℝ => W (s,r,y) finalTime)
      (F (s + q.val * (t-s),W (s,s + q.val * (t-s),y) finalTime))
      (s + q.val * (t-s)) := by
  obtain ⟨z,h0,hm,hd⟩ := normalizedPath hΩ hF ht
  have he := agreeOnSegment hΩ hF hb hg z h0 hm hd
  have hp : ContDiffAt ℝ ∞ (fun r : ℝ => (s,r,y)) (s + q.val * (t-s)) := by
    fun_prop
  have hline (p : ℝ → OdeParams E) (x : ℝ) (hpx : ContDiffAt ℝ ∞ p x)
      (hw : ContDiffAt ℝ ∞ W (p x)) :
      ContDiffAt ℝ ∞ (fun r => W (p r) finalTime) x :=
    (smoothEndpoint hw).comp x hpx
  have hu : ContDiffAt ℝ ∞ (fun r : ℝ => W (s,r,y) finalTime) (s + q.val * (t-s)) :=
    hline (fun r => (s,r,y)) (s + q.val * (t-s)) hp (hg q).2.2.1
  exact unscaleDerivative (F := F) (s := s) (t := t)
    (fun r => W (s,r,y) finalTime) z hne he hd q (hu.differentiableAt (by simp))

private theorem solutionOnInterval (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {a b s : ℝ} {y : E} (hs : s ∈ Ioo a b)
    (hg : ∀ t ∈ Ioo a b, BranchAt Ω F W (s,t,y)) :
    W (s,s,y) finalTime = y ∧
    (∀ t ∈ Ioo a b, (t,W (s,t,y) finalTime) ∈ Ω ∧
      HasDerivAt (fun r : ℝ => W (s,r,y) finalTime) (F (t,W (s,t,y) finalTime)) t) ∧
    ∀ z : ℝ → E, z s = y →
      (∀ t ∈ Ioo a b, (t,z t) ∈ Ω ∧ HasDerivAt z (F (t,z t)) t) →
      EqOn z (fun t => W (s,t,y) finalTime) (Ioo a b) := by
  have hb := hg s hs
  have hseg (t : ℝ) (ht : t ∈ Ioo a b) (q : Time) :
      BranchAt Ω F W (s,s + q.val * (t-s),y) := hg _ (betweenTimes hs ht q)
  refine ⟨diagonalValue hΩ hF hb finalTime,?_,?_⟩
  · intro t ht
    refine ⟨terminalGraph (hg t ht),?_⟩
    by_cases h : t = s
    · subst t
      -- At the initial time, use the left endpoint of a nondegenerate segment.
      obtain ⟨r,hsr,hrb⟩ := exists_between hs.2
      have hr : r ∈ Ioo a b := ⟨hs.1.trans hsr,hrb⟩
      have d := derivativeAlongSegment hΩ hF hb (hg r hr) (hseg r hr)
        (Ne.symm (ne_of_lt hsr)) initialTime
      have he : s + initialTime.val * (r-s) = s := by
        change s + (0 : ℝ) * (r-s) = s
        rw [zero_mul,add_zero]
      rw [he] at d
      exact d
    · have d := derivativeAlongSegment hΩ hF hb (hg t ht) (hseg t ht) h finalTime
      rw [endAffine s t] at d
      exact d
  · intro z hz0 hz t ht
    -- Rescale any competing solution and continue equality along all prefixes.
    let g : ℝ → E := fun r => z (s + r * (t-s))
    have h0 : g 0 = y := by simpa only [g,zero_mul,add_zero] using hz0
    have hm (q : Time) : (s + q.val * (t-s),g q.val) ∈ Ω :=
      (hz _ (betweenTimes hs ht q)).1
    have hd (q : Time) : HasDerivAt g ((t-s) • F (s + q.val * (t-s),g q.val)) q.val :=
      (hz _ (betweenTimes hs ht q)).2.scomp q.val (affineDerivative s (t-s) q.val)
    have he := agreeOnSegment hΩ hF hb (hseg t ht) g h0 hm hd finalTime
    change W (s,s + finalTime.val * (t-s),y) finalTime = z (s + finalTime.val * (t-s)) at he
    rw [endAffine s t] at he
    exact he.symm

end Paths

/-- Jointly smooth local evolution for the nonautonomous real ODE used in
   the coordinate argument of Lemma 3.15 of Nonlinear Riemann-Hilbert
   correspondence. The interval is `Ioo a b`. The field and evolution are
   represented by ambient functions with smoothness on their indicated
   open domains. Uniqueness means equality on the entire interval among
   solutions whose graphs lie in Ω. -/
theorem smoothLocalOdeEvolution (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω)
    (F : ℝ × E → E) (hF : ContDiffOn ℝ ∞ F Ω)
    (s₀ : ℝ) (y₀ : E) (h₀ : (s₀,y₀) ∈ Ω) :
    ∃ (a b : ℝ) (V : Set E) (U : ℝ × ℝ × E → E),
      s₀ ∈ Ioo a b ∧ IsOpen V ∧ y₀ ∈ V ∧ (Ioo a b ×ˢ V) ⊆ Ω ∧
      ContDiffOn ℝ ∞ U (Ioo a b ×ˢ (Ioo a b ×ˢ V)) ∧
      ∀ s ∈ Ioo a b, ∀ y ∈ V,
        U (s,s,y) = y ∧
        (∀ t ∈ Ioo a b, (t,U (s,t,y)) ∈ Ω ∧
          HasDerivAt (fun r : ℝ => U (s,r,y)) (F (t,U (s,t,y))) t) ∧
        ∀ z : ℝ → E, z s = y →
          (∀ t ∈ Ioo a b, (t,z t) ∈ Ω ∧ HasDerivAt z (F (t,z t)) t) →
          EqOn z (fun t => U (s,t,y)) (Ioo a b) := by
  obtain ⟨W,hw⟩ := localPathFamily hΩ hF h₀
  have hn : {p | BranchAt Ω F W p} ∈ 𝓝 (s₀,s₀,y₀) := hw
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  let a := s₀ - δ
  let b := s₀ + δ
  have htime (r : ℝ) (hr : r ∈ Ioo a b) : dist r s₀ < δ := by
    apply Metric.mem_ball.mp
    rw [Real.ball_eq_Ioo]
    exact hr
  have hprod (s t : ℝ) (y : E) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
      (hy : y ∈ Metric.ball y₀ δ) : BranchAt Ω F W (s,t,y) := by
    have hm : (s,t,y) ∈ Metric.ball (s₀,s₀,y₀) δ := by
      change max (dist s s₀) (max (dist t s₀) (dist y y₀)) < δ
      exact max_lt_iff.mpr ⟨htime s hs,max_lt_iff.mpr ⟨htime t ht,Metric.mem_ball.mp hy⟩⟩
    exact hball hm
  refine ⟨a,b,Metric.ball y₀ δ,(fun p => W p finalTime),
    ⟨sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩,
    Metric.isOpen_ball,Metric.mem_ball_self hδ,?_,?_,?_⟩
  · rintro ⟨s,y⟩ ⟨hs,hy⟩
    have hd := hprod s s y hs hs hy
    have hm := terminalGraph hd
    rwa [diagonalValue hΩ hF hd finalTime] at hm
  · rintro ⟨s,t,y⟩ ⟨hs,ht,hy⟩
    exact (smoothEndpoint (hprod s t y hs ht hy).2.2.1).contDiffWithinAt
  · intro s hs y hy
    exact solutionOnInterval hΩ hF hs (fun t ht => hprod s t y hs ht hy)

end NzLean.HolomorphicConnections

end
