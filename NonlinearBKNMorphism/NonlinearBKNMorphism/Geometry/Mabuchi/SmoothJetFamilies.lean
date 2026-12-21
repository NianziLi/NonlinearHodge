import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerMetricRealization

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold BigOperators
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization

namespace ComplexFiberBundle.Geometry.Mabuchi.SmoothJetFamilies

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

/- The smooth topology used for the Kähler class tests individual scalar
coefficients. The metric transporter theorem tests the scalar evaluation
on the total space of two tangent slots. We pass between these two
coordinate descriptions by expanding the slots in a finite basis. -/

private structure JetFamily (P : Type*) [TopologicalSpace P]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (U : Set Z) where
  V : ℕ → Type u
  [Vadd : ∀ i, NormedAddCommGroup (V i)]
  [Vspace : ∀ i, NormedSpace ℝ (V i)]
  value : ∀ i, P → Z → V i
  step : ∀ i, V (i+1) → Z →L[ℝ] V i
  smooth : ∀ i, ContDiff ℝ ∞ (step i)
  joint : ∀ i p z, z ∈ U → ContinuousAt
    (fun t : P × Z => value i t.1 t.2) (p,z)
  diff : ∀ i p z, z ∈ U → HasFDerivAt (value i p)
    (step i (value (i+1) p z)) z

section Calculus

variable {P : Type*} [TopologicalSpace P]
  {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private instance levelAdd (J : JetFamily P U) (i : ℕ) :
    NormedAddCommGroup (J.V i) := J.Vadd i

private instance levelSpace (J : JetFamily P U) (i : ℕ) :
    NormedSpace ℝ (J.V i) := J.Vspace i

private lemma isoSmooth (e : F ≃ₗᵢ[ℝ] G) :
    ContDiff ℝ ∞ (fun x => e x) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

private lemma isoSub (e : F ≃ₗᵢ[ℝ] G) (x y : F) :
    e (x - y) = e x - e y :=
  map_sub e.toContinuousLinearEquiv.toContinuousLinearMap x y

private lemma smoothFDAt {f : F → G} {x : F}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : F => f)) (x,x) :=
    hf.comp (x,x) contDiff_snd.contDiffAt
  have hi : ContDiffAt ℝ ∞ (@id F) x := contDiffAt_id
  exact h.fderiv hi (by simp)

private lemma smoothBilinear (B : F →L[ℝ] G →L[ℝ] H)
    {a : Z → F} {b : Z → G}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => B (a z) (b z)) := by
  have hB : ContDiff ℝ ∞ (fun z : Z => B (a z)) := B.contDiff.comp ha
  exact hB.clm_apply hb

private lemma smoothComp {a : Z → G →L[ℝ] H} {b : Z → F →L[ℝ] G}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => (a z).comp (b z)) := by
  exact smoothBilinear (a := a) (b := b) (ContinuousLinearMap.compL ℝ F G H) ha hb

private lemma smoothCompProd {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : Z → G →L[ℝ] H} {b : D → F →L[ℝ] G}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun t : Z × D => (a t.1).comp (b t.2)) := by
  have h₁ : ContDiff ℝ ∞ (fun t : Z × D => a t.1) := ha.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun t : Z × D => b t.2) := hb.comp contDiff_snd
  exact smoothComp h₁ h₂

private lemma smoothPair {a : Z → F →L[ℝ] G} {b : Z → F →L[ℝ] H}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => (a z).prod (b z)) := by
  let L := ContinuousLinearMap.inl ℝ G H
  let R := ContinuousLinearMap.inr ℝ G H
  have hL : ContDiff ℝ ∞ (fun _ : Z => L) := contDiff_const
  have hR : ContDiff ℝ ∞ (fun _ : Z => R) := contDiff_const
  have e : (fun z => (a z).prod (b z)) =
      (fun z => L.comp (a z) + R.comp (b z)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    change (a z v,b z v) = (a z v,(0 : H)) + ((0 : G),b z v)
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [e]
  exact (smoothComp hL ha).add (smoothComp hR hb)

private def JetFamily.pair (J K : JetFamily P U) : JetFamily P U where
  V i := J.V i × K.V i
  value i p z := (J.value i p z,K.value i p z)
  step i t := (J.step i t.1).prod (K.step i t.2)
  smooth i := smoothPair ((J.smooth i).comp contDiff_fst)
    ((K.smooth i).comp contDiff_snd)
  joint i p z hz := (J.joint i p z hz).prodMk (K.joint i p z hz)
  diff i p z hz := (J.diff i p z hz).prodMk (K.diff i p z hz)

private def JetFamily.tail (J : JetFamily P U) : JetFamily P U where
  V i := J.V (i+1)
  value i := J.value (i+1)
  step i := J.step (i+1)
  smooth i := J.smooth (i+1)
  joint i := J.joint (i+1)
  diff i := J.diff (i+1)

private def coordinateFamily (U : Set Z) : JetFamily P U where
  V _ := Z
  value _ _ z := z
  step _ _ := ContinuousLinearMap.id ℝ Z
  smooth _ := contDiff_const
  joint _ _ _ _ := continuous_snd.continuousAt
  diff _ _ _ _ := (ContinuousLinearMap.id ℝ Z).hasFDerivAt

private def Factors (U : Set Z) (f : P → Z → F) : Prop :=
  ∃ (J : JetFamily P U) (g : J.V 0 → F), ContDiff ℝ ∞ g ∧
    ∀ p z, z ∈ U → f p z = g (J.value 0 p z)

private lemma smoothFactors {g : Z → F} (hg : ContDiff ℝ ∞ g) :
    Factors U (fun _ : P => g) :=
  ⟨coordinateFamily (P := P) U,g,hg,fun _ _ _ => rfl⟩

private lemma Factors.congrOn {f g : P → Z → F} (hf : Factors U f)
    (he : ∀ p z, z ∈ U → g p z = f p z) : Factors U g := by
  obtain ⟨J,a,ha,h⟩ := hf
  exact ⟨J,a,ha,fun p z hz => (he p z hz).trans (h p z hz)⟩

private lemma Factors.post {f : P → Z → F} (hf : Factors U f)
    {g : F → G} (hg : ContDiff ℝ ∞ g) :
    Factors U (fun p z => g (f p z)) := by
  obtain ⟨J,a,ha,h⟩ := hf
  exact ⟨J,g ∘ a,hg.comp ha,fun p z hz => congrArg g (h p z hz)⟩

private lemma Factors.pair {f : P → Z → F} {g : P → Z → G}
    (hf : Factors U f) (hg : Factors U g) :
    Factors U (fun p z => (f p z,g p z)) := by
  obtain ⟨J,a,ha,ea⟩ := hf
  obtain ⟨K,b,hb,eb⟩ := hg
  refine ⟨J.pair K,fun t : J.V 0 × K.V 0 => (a t.1,b t.2),?_,?_⟩
  · exact (ha.comp contDiff_fst).prodMk (hb.comp contDiff_snd)
  · intro p z hz
    exact Prod.ext (ea p z hz) (eb p z hz)

private lemma Factors.derivative {f : P → Z → F}
    (hf : Factors U f) (hU : IsOpen U) :
    Factors U (fun p => fderiv ℝ (f p)) := by
  obtain ⟨J,g,hg,he⟩ := hf
  refine ⟨J.pair J.tail,fun t : J.V 0 × J.V 1 =>
    (fderiv ℝ g t.1).comp (J.step 0 t.2),?_,?_⟩
  · have hd : ContDiff ℝ ∞ (fderiv ℝ g) :=
      contDiff_iff_contDiffAt.mpr fun _ => smoothFDAt hg.contDiffAt
    have hs := smoothCompProd hd (J.smooth 0)
    exact hs
  · intro p z hz
    have h : f p =ᶠ[𝓝 z] g ∘ J.value 0 p := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact he p y hy
    have hd := (hg.differentiable (by simp) (J.value 0 p z)).hasFDerivAt
    exact ((hd.comp z (J.diff 0 p z hz)).congr_of_eventuallyEq h).fderiv

private lemma Factors.iterates {f : P → Z → F} (hf : Factors U f)
    (hU : IsOpen U) (n : ℕ) :
    Factors U (fun p => iteratedFDeriv ℝ n (f p)) := by
  induction n with
  | zero =>
    exact hf.post (isoSmooth (continuousMultilinearCurryFin0 ℝ Z F).symm)
  | succ n ih =>
    exact (ih.derivative hU).post (isoSmooth
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Z) F).symm)

private lemma Factors.contAt {f : P → Z → F} (hf : Factors U f)
    (hU : IsOpen U) (p : P) (z : Z) (hz : z ∈ U) :
    ContinuousAt (fun t : P × Z => f t.1 t.2) (p,z) := by
  obtain ⟨J,g,hg,he⟩ := hf
  have h : Tendsto (fun t : P × Z => g (J.value 0 t.1 t.2))
      (𝓝 (p,z)) (𝓝 (g (J.value 0 p z))) :=
    (hg.continuous.tendsto _).comp (J.joint 0 p z hz).tendsto
  change Tendsto (fun t : P × Z => f t.1 t.2) (𝓝 (p,z)) (𝓝 (f p z))
  rw [he p z hz]
  apply h.congr'
  have hn : ∀ᶠ t : P × Z in 𝓝 (p,z), t.2 ∈ U :=
    (continuous_snd.tendsto (p,z)) (hU.mem_nhds hz)
  filter_upwards [hn] with t ht
  exact (he t.1 t.2 ht).symm

private lemma Factors.times {f g : P → Z → ℝ}
    (hf : Factors U f) (hg : Factors U g) :
    Factors U (fun p z => f p z * g p z) :=
  (hf.pair hg).post (g := fun t : ℝ × ℝ => t.1 * t.2)
    (contDiff_fst.mul contDiff_snd)

private lemma sumFactors {ι : Type*} (s : Finset ι) (f : ι → P → Z → ℝ)
    (h : ∀ i, Factors U (f i)) :
    Factors U (fun p z => ∑ i ∈ s, f i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (smoothFactors (P := P) (U := U) (g := fun _ : Z => (0 : ℝ)) contDiff_const)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).pair ih).post (g := fun t : ℝ × ℝ => t.1 + t.2)
      (contDiff_fst.add contDiff_snd)

end Calculus

section Coefficients

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

private lemma smoothIter {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n f) x := by
  induction n with
  | zero =>
    exact (isoSmooth (continuousMultilinearCurryFin0 ℝ E ℝ).symm).contDiffAt.comp x h
  | succ n ih =>
    exact (isoSmooth (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => E) ℝ).symm).contDiffAt.comp x (smoothFDAt ih)

private lemma iterSub {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (n : ℕ) (x : E) (hx : x ∈ U) :
    iteratedFDeriv ℝ n (fun y => f y - g y) x =
      iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x := by
  induction n generalizing x with
  | zero => exact map_sub (continuousMultilinearCurryFin0 ℝ E ℝ).symm (f x) (g x)
  | succ n ih =>
    have h := ((smoothIter (hf x hx) n).differentiableAt (by simp)).hasFDerivAt.sub
      ((smoothIter (hg x hx) n).differentiableAt (by simp)).hasFDerivAt
    have he : iteratedFDeriv ℝ n (fun y => f y - g y) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => E) ℝ).symm
    have hs := isoSub e (fderiv ℝ (iteratedFDeriv ℝ n f) x)
      (fderiv ℝ (iteratedFDeriv ℝ n g) x)
    exact (congrArg (fun D => e D) (h.congr_of_eventuallyEq he).fderiv).trans hs

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private lemma coeffSmooth {w0 : X → Bil E} (w : ↥(H0 w0))
    (p : X) (u v z : E) (hz : z ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (coefficient w.val p u v) z := by
  have hs : ContDiffAt ℝ ∞ (twoChart w.val p) z := (w.property.1.1.2 p z hz).1
  have h : ContDiffAt ℝ ∞ (fun x => twoChart w.val p x u v) z :=
    (hs.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_target.mem_nhds hz] with x hx
  simp only [coefficient,if_pos hx]

variable [FiniteDimensional ℝ E]

private lemma jointCoeff {w0 : X → Bil E} (p : X) (u v : E)
    (n : ℕ) (w : ↥(H0 w0)) (x : E) (hx : x ∈ (chartAt E p).target) :
    letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
    ContinuousAt (fun t : ↥(H0 w0) × E =>
      iteratedFDeriv ℝ n (coefficient t.1.val p u v) t.2) (w,x) := by
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((chartAt E p).open_target.mem_nhds hx)
  let K := closedBall x (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hn : K ∈ 𝓝 x := closedBall_mem_nhds _ (half_pos hr)
  have hs : K ⊆ (chartAt E p).target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  let b : Probe E X :=
    { a := p
      K := K
      n := n
      compact := hK
      inside := hs
      center := coefficient w.val p u v
      smooth := fun y hy => coeffSmooth w p u v y hy
      u := u
      v := v }
  let D := fun (k : ↥(H0 w0)) (y : E) =>
    iteratedFDeriv ℝ n (coefficient k.val p u v) y
  have hd (k : ↥(H0 w0)) (y : E) (hy : y ∈ (chartAt E p).target) :
      ContinuousAt (D k) y := (smoothIter (coeffSmooth k p u v y hy) n).continuousAt
  have rep (k : ↥(H0 w0)) : probeValue k.val b =
      sSup ((fun y => dist (D k y) (D w y)) '' K) := by
    unfold probeValue
    apply congrArg sSup
    apply Set.image_congr
    intro y hy
    have he := iterSub (chartAt E p).open_target (coeffSmooth k p u v)
      (coeffSmooth w p u v) n y (hs hy)
    change ‖iteratedFDeriv ℝ n (fun a => coefficient k.val p u v a -
      coefficient w.val p u v a) y‖ = dist (D k y) (D w y)
    rw [he,dist_eq_norm]
  have hz : probeValue w.val b = 0 := by
    have he : (fun y => dist (D w y) (D w y)) '' K = {0} := by
      ext s
      constructor
      · rintro ⟨y,_,rfl⟩
        exact Set.mem_singleton_iff.mpr (dist_self _)
      · intro h
        exact ⟨x,mem_of_mem_nhds hn,(dist_self _).trans (Set.mem_singleton_iff.mp h).symm⟩
    rw [rep w,he,csSup_singleton]
  have bound (k : ↥(H0 w0)) (y : E) (hy : y ∈ K) :
      dist (D k y) (D w y) ≤ probeValue k.val b := by
    rw [rep k]
    have hc : ContinuousOn (fun z => dist (D k z) (D w z)) K := by
      intro z hz
      have hdist : ContinuousAt (fun y => dist (D k y) (D w y)) z :=
        (hd k z (hs hz)).dist (hd w z (hs hz))
      exact hdist.continuousWithinAt
    exact le_csSup (hK.image_of_continuousOn hc).bddAbove ⟨y,hy,rfl⟩
  have hp : Continuous (fun k : ↥(H0 w0) => probeValue k.val) := continuous_induced_dom
  have hb : Continuous (fun k : ↥(H0 w0) => probeValue k.val b) :=
    (continuous_apply b).comp hp
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h₁ : ∀ᶠ t : ↥(H0 w0) × E in 𝓝 (w,x), probeValue t.1.val b < ε/2 :=
    ((hb.comp continuous_fst).tendsto (w,x))
      (Iio_mem_nhds (show probeValue w.val b < ε/2 by rw [hz]; exact half_pos hε))
  have h₂ : ∀ᶠ t : ↥(H0 w0) × E in 𝓝 (w,x), dist (D w t.2) (D w x) < ε/2 :=
    (Metric.tendsto_nhds.mp ((hd w x hx).tendsto.comp
      (continuous_snd.tendsto (w,x)))) _ (half_pos hε)
  have h₃ : ∀ᶠ t : ↥(H0 w0) × E in 𝓝 (w,x), t.2 ∈ K :=
    (continuous_snd.tendsto (w,x)) hn
  filter_upwards [h₁,h₂,h₃] with t ht ht' htK
  exact lt_of_le_of_lt (dist_triangle (D t.1 t.2) (D w t.2) (D w x))
    (lt_of_lt_of_eq (add_lt_add (lt_of_le_of_lt (bound t.1 t.2 htK) ht) ht')
      (add_halves ε))

private lemma coeffFactors (w0 : X → Bil E) (p : X) (u v : E) :
    letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
    Factors {t : E × E × E | t.1 ∈ (chartAt E p).target}
      (fun (w : ↥(H0 w0)) (t : E × E × E) => coefficient w.val p u v t.1) := by
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  let U := {t : E × E × E | t.1 ∈ (chartAt E p).target}
  let π := ContinuousLinearMap.fst ℝ E (E × E)
  let C (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n+1) => E) ℝ
  let J : JetFamily ↥(H0 w0) U :=
    { V := fun n => ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
      value := fun n w t => iteratedFDeriv ℝ n (coefficient w.val p u v) t.1
      step := fun n L => (C n L).comp π
      smooth := by
        intro n
        have hC := isoSmooth
          (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ)
          (G := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
          (C n)
        have hπ : ContDiff ℝ ∞ (fun _ : ContinuousMultilinearMap ℝ
            (fun _ : Fin (n+1) => E) ℝ => π) := contDiff_const
        have hs := smoothComp hC hπ
        exact hs
      joint := by
        intro n w t ht
        have hc : ContinuousAt (fun s : ↥(H0 w0) × E × E × E => (s.1,s.2.1))
            (w,t) := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
        have hj := (jointCoeff p u v n w t.1 ht).tendsto.comp hc.tendsto
        exact hj
      diff := by
        intro n w t ht
        let f := coefficient w.val p u v
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) t.1 :=
          (smoothIter (coeffSmooth w p u v t.1 ht) n).differentiableAt (by simp)
        have he : C n (iteratedFDeriv ℝ (n+1) f t.1) =
            fderiv ℝ (iteratedFDeriv ℝ n f) t.1 := (C n).apply_symm_apply _
        change HasFDerivAt (fun s : E × E × E => iteratedFDeriv ℝ n f s.1)
          ((C n (iteratedFDeriv ℝ (n+1) f t.1)).comp π) t
        rw [he]
        exact hd.hasFDerivAt.comp t π.hasFDerivAt }
  let e := continuousMultilinearCurryFin0 ℝ E ℝ
  refine ⟨J,fun L => e L,isoSmooth e,?_⟩
  intro w t _
  exact (e.apply_symm_apply (coefficient w.val p u v t.1)).symm

private lemma expandBil {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (T : Bil E) (x y : E) :
    T x y = ∑ i, b.repr x i * ∑ j, b.repr y j * T (b i) (b j) := by
  calc
    T x y = T.flip y (∑ i, b.repr x i • b i) := by rw [b.sum_repr]; rfl
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul,smul_eq_mul]
      apply congrArg (fun r : ℝ => b.repr x i * r)
      change T (b i) y = _
      calc
        _ = T (b i) (∑ j, b.repr y j • b j) := by rw [b.sum_repr]
        _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

/-- Joint continuity of every derivative of the evaluation of the tensor
obtained by contracting the second slot with the complex structure.
Only the values on the open chart target enter the proof. -/
theorem joint_chart_evaluation (w0 : X → Bil E) (p : X) :
    letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
    ∀ f : ↥(H0 w0) → E × E × E → ℝ,
      (∀ (w : ↥(H0 w0)) (t : E × E × E), t.1 ∈ (chartAt E p).target →
        f w t = twoChart w.val p t.1 t.2.1 (Complex.I • t.2.2)) →
      ∀ (w : ↥(H0 w0)) (t : E × E × E), t.1 ∈ (chartAt E p).target →
        ContinuousAt (fun s : ↥(H0 w0) × E × E × E => f s.1 s.2) (w,t) ∧
        ∀ n : ℕ, ContinuousAt (fun s : ↥(H0 w0) × E × E × E =>
          iteratedFDeriv ℝ n (f s.1) s.2) (w,t) := by
  classical
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  refine fun f hf => ?_
  let U := {t : E × E × E | t.1 ∈ (chartAt E p).target}
  have hU : IsOpen U := (chartAt E p).open_target.preimage continuous_fst
  let b := Module.finBasis ℝ E
  let R : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have ha (i : Fin (Module.finrank ℝ E)) :
      Factors U (fun (_ : ↥(H0 w0)) (t : E × E × E) => b.repr t.2.1 i) := by
    apply smoothFactors
    exact (b.coord i).toContinuousLinearMap.contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hb (j : Fin (Module.finrank ℝ E)) :
      Factors U (fun (_ : ↥(H0 w0)) (t : E × E × E) => b.repr (R t.2.2) j) := by
    apply smoothFactors
    exact (b.coord j).toContinuousLinearMap.contDiff.comp
      (R.contDiff.comp (contDiff_snd.comp contDiff_snd))
  let D := fun (i j : Fin (Module.finrank ℝ E)) (w : ↥(H0 w0)) (t : E × E × E) =>
    b.repr (R t.2.2) j * coefficient w.val p (b i) (b j) t.1
  have hd (i j : Fin (Module.finrank ℝ E)) : Factors U (D i j) :=
    (hb j).times (coeffFactors w0 p (b i) (b j))
  let L := fun (i : Fin (Module.finrank ℝ E)) (w : ↥(H0 w0)) (t : E × E × E) =>
    b.repr t.2.1 i * ∑ j, D i j w t
  have hl (i : Fin (Module.finrank ℝ E)) : Factors U (L i) :=
    (ha i).times (sumFactors Finset.univ (D i) (hd i))
  have h : Factors U f := by
    refine (sumFactors Finset.univ L hl).congrOn ?_
    intro w t ht
    have ht' : t.1 ∈ (chartAt E p).target := ht
    rw [hf w t ht']
    change twoChart w.val p t.1 t.2.1 (R t.2.2) = _
    rw [expandBil b]
    simp only [L,D,coefficient,if_pos ht']
  intro w t ht
  exact ⟨h.contAt hU w t ht,fun n => (h.iterates hU n).contAt hU w t ht⟩

end Coefficients

end ComplexFiberBundle.Geometry.Mabuchi.SmoothJetFamilies

end
