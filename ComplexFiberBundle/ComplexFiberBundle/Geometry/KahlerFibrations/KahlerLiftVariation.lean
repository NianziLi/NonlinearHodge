import ComplexFiberBundle.Geometry.KahlerFibrations.ParametricLiftSmoothness

/-! Li–Sheng, proof of Proposition 4.10. The two tensor evaluations used
below are omega and the real metric omega(-,J-). Their infinitesimal
invariance is the coordinate form of the Kähler connection equations.
The variational equation computes actual derivatives of transported points. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f} {A : OneZeroConnection P}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Smooth, vertically closed, positive real (1,1)-forms in the bundle
coordinates. The overlap law uses the derivative of the actual change of chart. -/
structure FiberMetric (P : ComplexBundle n m Y f) where
  form : S × Y → TotalModel n m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ
  smooth : ∀ i, ∀ z ∈ (P.chart i).target, ContDiffAt ℝ ∞ (form i) z
  skew : ∀ i, ∀ z ∈ (P.chart i).target, ∀ a b, form i z a b = -form i z b a
  hermitian : ∀ i, ∀ z ∈ (P.chart i).target, ∀ a b,
    form i z (P.J i z a) (P.J i z b) = form i z a b
  positive : ∀ i, ∀ z ∈ (P.chart i).target, ∀ a, a ≠ 0 → 0 < form i z a (P.J i z a)
  closed : ∀ i, ∀ z ∈ (P.chart i).target, ∀ a b c : Coord m,
    fderiv ℝ (form i) z (0,a) b c + fderiv ℝ (form i) z (0,b) c a +
      fderiv ℝ (form i) z (0,c) a b = 0
  overlap : ∀ i j x, x ∈ (P.chart i).source → x ∈ (P.chart j).source →
    ∀ a b : Coord m, let T := transitionD (P.chart i) (P.chart j) x
    form i (P.chart i x) a b =
      form j (P.chart j x) (T (0,a)).2 (T (0,b)).2

def tensor (M : FiberMetric P) (i : S × Y)
    (z : TotalModel n m × TotalModel n m × TotalModel n m) : ℝ × ℝ :=
  (M.form i z.1 z.2.1.2 z.2.2.2,
   M.form i z.1 z.2.1.2 (P.J i z.1 z.2.2.2))

abbrev DbarCoefficients (n m : ℕ) (S Y : Type u) :=
  S × Y → TotalModel n m → Coord n → Coord m

/-- The quotient by the vertical (0,1)-space reads the vertical part of
(a + i b) as a + J b. The first equation identifies the given Dolbeault
operator with the quotient of the conjugate lift. The second equation is
the Lie derivative on two vertical inputs, written using the tangent lift
of the horizontal vector field. It is a pointwise first-order equation. -/
structure AssociatedKahler (M : FiberMetric P) (d : DbarCoefficients n m S Y)
    (A : OneZeroConnection P) : Prop where
  induces : ∀ i, ∀ z ∈ (P.chart i).target, ∀ b : Coord n,
    d i z b = (2 : ℝ)⁻¹ • ((field A i b z).2 + P.J i z (field A i (Complex.I • b) z).2)
  preserves : ∀ i, ∀ z ∈ (P.chart i).target, ∀ u : Coord n, ∀ a b : Coord m,
    let V := field A i u
    fderiv ℝ (tensor M i) (z,(0,a),(0,b))
      (V z,fderiv ℝ V z (0,a),fderiv ℝ V z (0,b)) = 0

variable {M : FiberMetric P} {d : DbarCoefficients n m S Y}

lemma tensorDiff (M : FiberMetric P) (i : S × Y)
    (p : TotalModel n m × TotalModel n m × TotalModel n m)
    (hp : p.1 ∈ (P.chart i).target) : DifferentiableAt ℝ (tensor M i) p := by
  have ha : ContDiff ℝ ∞ (fun z : TotalModel n m × TotalModel n m × TotalModel n m =>
      z.2.1.2) := contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ (fun z : TotalModel n m × TotalModel n m × TotalModel n m =>
      z.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hf := (M.smooth i p.1 hp).comp p contDiff_fst.contDiffAt
  have hj := (P.smooth_J i p.1 hp).comp p contDiff_fst.contDiffAt
  have hw := hf.clm_apply ha.contDiffAt
  exact ((hw.clm_apply hb.contDiffAt).prodMk
    (hw.clm_apply (hj.clm_apply hb.contDiffAt))).differentiableAt (by simp)

lemma tensorZero (h : AssociatedKahler M d A) (i : S × Y)
    {z v w : TotalModel n m} (hz : z ∈ (P.chart i).target)
    (hv : v.1 = 0) (hw : w.1 = 0) (u : Coord n) :
    fderiv ℝ (tensor M i) (z,v,w)
      (field A i u z,fderiv ℝ (field A i u) z v,fderiv ℝ (field A i u) z w) = 0 := by
  rcases v with ⟨p,a⟩
  rcases w with ⟨q,b⟩
  change p = 0 at hv
  change q = 0 at hw
  subst p
  subst q
  exact h.preserves i z hz u a b

/-- Differentiating a family in a single level set gives a vertical vector. -/
lemma vertical {x : Q → X} {a : Q} (hx : Plot P x a)
    {s : S} (hs : ∀ q, f (x q) = s) (i : S × Y) (hi : x a ∈ (P.chart i).source)
    (v : Q) : (fderiv ℝ (fun q => P.chart i (x q)) a v).1 = 0 := by
  let L : TotalModel n m →L[ℝ] Coord n := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  have dd := L.hasFDerivAt.comp a ((hx.2 i hi).differentiableAt (by simp)).hasFDerivAt
  have dz : HasFDerivAt (fun _ : Q => chartAt (Coord n) i.1 s) (0 : Q →L[ℝ] Coord n) a := by
    apply hasFDerivAt_const
  have he : (fun q => (P.chart i (x q)).1) =ᶠ[𝓝 a] fun _ => chartAt (Coord n) i.1 s := by
    filter_upwards [hx.1.eventually ((P.chart i).open_source.eventually_mem hi)] with q hq
    rw [P.chart_eq i _ hq,hs q]
  exact congrArg (fun T : Q →L[ℝ] Coord n => T v) (dd.unique (dz.congr_of_eventuallyEq he))

def reading (M : FiberMetric P) (i : S × Y) (x : Q → X) (a v w : Q) : ℝ × ℝ :=
  tensor M i (P.chart i (x a),fderiv ℝ (fun q => P.chart i (x q)) a v,
    fderiv ℝ (fun q => P.chart i (x q)) a w)

lemma readingChange (M : FiberMetric P) {x : Q → X} {a : Q} (hx : Plot P x a)
    {s : S} (hs : ∀ q, f (x q) = s) (i j : S × Y) (hi : x a ∈ (P.chart i).source)
    (hj : x a ∈ (P.chart j).source) (v w : Q) :
    reading M i x a v w = reading M j x a v w := by
  let D := fderiv ℝ (fun q => P.chart i (x q)) a
  let E := fderiv ℝ (fun q => P.chart j (x q)) a
  let L := transitionD (P.chart i) (P.chart j) (x a)
  have dt : HasFDerivAt (fun z => P.chart j ((P.chart i).symm z)) L (P.chart i (x a)) :=
    ((transitionSmooth P i j _ hi hj).differentiableAt (by simp)).hasFDerivAt
  have dc := dt.comp a ((hx.2 i hi).differentiableAt (by simp)).hasFDerivAt
  have eq : (fun q => P.chart j (x q)) =ᶠ[𝓝 a]
      fun q => P.chart j ((P.chart i).symm (P.chart i (x q))) := by
    filter_upwards [hx.1.eventually ((P.chart i).open_source.eventually_mem hi)] with q hq
    rw [(P.chart i).left_inv hq]
  have de (b : Q) : E b = L (0,(D b).2) := by
    have he : E b = L (D b) :=
      congrArg (fun T : Q →L[ℝ] TotalModel n m => T b) (dc.congr_of_eventuallyEq eq).fderiv
    have hv : D b = (0,(D b).2) := Prod.ext (vertical hx hs i hi b) rfl
    exact he.trans (congrArg L hv)
  have ej : P.J j (P.chart j (x a)) (L (0,(D w).2)).2 =
      (L (0,P.J i (P.chart i (x a)) (D w).2)).2 :=
    (congrArg Prod.snd (P.change_J i j _ hi hj (D w).2)).symm
  change (M.form i (P.chart i (x a)) (D v).2 (D w).2,
    M.form i (P.chart i (x a)) (D v).2 (P.J i (P.chart i (x a)) (D w).2)) =
    (M.form j (P.chart j (x a)) (E v).2 (E w).2,
    M.form j (P.chart j (x a)) (E v).2 (P.J j (P.chart j (x a)) (E w).2))
  rw [de v,de w,ej]
  exact Prod.ext (M.overlap i j _ hi hj (D v).2 (D w).2)
    (M.overlap i j _ hi hj (D v).2 (P.J i (P.chart i (x a)) (D w).2))

private lemma constantOn {J : Set ℝ} (hJ : Convex ℝ J) {g : ℝ → ℝ × ℝ}
    (hd : ∀ r ∈ J, HasDerivAt g 0 r) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    g s = g t := by
  have dz : ∀ r ∈ J, HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℝ × ℝ) J r := by
    intro r hr
    have h : HasDerivWithinAt g 0 J r := (hd r hr).hasDerivWithinAt
    simpa using h.hasFDerivWithinAt
  have hb : ∀ _ ∈ J, ‖(0 : ℝ →L[ℝ] ℝ × ℝ)‖ ≤ (0 : ℝ) :=
    fun _ _ => le_of_eq norm_zero
  have h := hJ.norm_image_sub_le_of_norm_hasFDerivWithin_le dz hb hs ht
  rw [zero_mul] at h
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  first | exact e | exact e.symm

private lemma localInvariant (h : AssociatedKahler M d A) {g : ℝ → S}
    (c : Q → ℝ → X) (hc : ∀ q, Lifts A g (c q)) (a v w : Q) (i : S × Y)
    {K : Set ℝ} (hK : IsOpen K) (hcv : Convex ℝ K)
    (G : ℝ × Q → TotalModel n m)
    (he : ∀ᶠ q in 𝓝 a, ∀ r ∈ K ∩ timeInterval, c q r ∈ (P.chart i).source ∧
      P.chart i (c q r) = G (r,q) ∧ ContDiffAt ℝ ∞ G (r,q))
    (hp : ∀ r ∈ timeInterval, Plot P (fun q => c q r) a)
    {s t : ℝ} (hs : s ∈ K ∩ timeInterval) (ht : t ∈ K ∩ timeInterval) :
    reading M i (fun q => c q s) a v w = reading M i (fun q => c q t) a v w := by
  let J := K ∩ timeInterval
  let V := fun r => field A i (speed n g i.1 r)
  have base := he.self_of_nhds
  have hz (r : ℝ) (hr : r ∈ J) : G (r,a) ∈ (P.chart i).target := by
    rw [← (base r hr).2.1]
    exact (P.chart i).map_source (base r hr).1
  have ode (r : ℝ) (hr : r ∈ J) :
      ∀ᶠ q in 𝓝 a, direction G (1,0) (r,q) = V r (G (r,q)) := by
    filter_upwards [he] with q hq
    have eq : EqOn (fun u => P.chart i (c q u)) (fun u => G (u,q)) J :=
      fun u hu => (hq u hu).2.1
    have dt := localTimeD hK hr
      (timeD ((hq r hr).2.2.differentiableAt (by simp))) eq
    have dx := liftODE (hc q) r hr.2 i (hq r hr).1
    rw [← dt.derivWithin (timeUnique hr.2),dx.derivWithin (timeUnique hr.2),
      (hq r hr).2.1]
  have col (r : ℝ) (hr : r ∈ J) (b : Q) :
      fderiv ℝ (fun q => P.chart i (c q r)) a b = direction G (0,b) (r,a) := by
    have eg : (fun q => P.chart i (c q r)) =ᶠ[𝓝 a] fun q => G (r,q) :=
      he.mono fun _ hq => (hq r hr).2.1
    have dg := (base r hr).2.2.differentiableAt (by simp)
    rw [((spaceDiff dg).hasFDerivAt.congr_of_eventuallyEq eg).fderiv]
    exact spaceD dg b
  have vert (r : ℝ) (hr : r ∈ J) (b : Q) : (direction G (0,b) (r,a)).1 = 0 := by
    rw [← col r hr b]
    exact vertical (hp r hr.2) (fun q => liftBase (hc q) r hr.2) i (base r hr).1 b
  let W := fun r => (G (r,a),direction G (0,v) (r,a),direction G (0,w) (r,a))
  let T := fun r => tensor M i (W r)
  have rep (r : ℝ) (hr : r ∈ J) : reading M i (fun q => c q r) a v w = T r := by
    unfold reading
    rw [col r hr v,col r hr w,(base r hr).2.1]
  have der (r : ℝ) (hr : r ∈ J) : HasDerivAt T 0 r := by
    have gg := (base r hr).2.2
    have dv : DifferentiableAt ℝ (V r) (G (r,a)) :=
      (fieldSmooth A i _ (hz r hr)).differentiableAt (by simp)
    have dt := timeD (gg.differentiableAt (by simp))
    rw [(ode r hr).self_of_nhds] at dt
    let B := (V r (G (r,a)),fderiv ℝ (V r) (G (r,a)) (direction G (0,v) (r,a)),
      fderiv ℝ (V r) (G (r,a)) (direction G (0,w) (r,a)))
    have dw : HasDerivAt W B r := dt.prodMk
      ((variation gg dv (ode r hr) v).prodMk (variation gg dv (ode r hr) w))
    have dd : HasDerivAt T (fderiv ℝ (tensor M i) (W r) B) r :=
      (tensorDiff M i (W r) (hz r hr)).hasFDerivAt.comp_hasDerivAt r dw
    have zero : fderiv ℝ (tensor M i) (W r) B = 0 :=
      tensorZero h i (hz r hr) (vert r hr v) (vert r hr w) (speed n g i.1 r)
    rw [zero] at dd
    exact dd
  rw [rep s hs,rep t ht]
  exact constantOn (hcv.inter timeConvex) der hs ht

/-- Pullback of both tensors is constant along every smooth segment. -/
theorem liftsPreserve (h : AssociatedKahler M d A) {g : ℝ → S}
    (hg : SmoothBundlePath n g) (c : Q → ℝ → X) (hc : ∀ q, Lifts A g (c q))
    (a : Q) (h0 : ∀ᶠ q in 𝓝 a, Plot P (fun y => c y 0) q)
    (v w : Q) (i j : S × Y) (hi : c a 0 ∈ (P.chart i).source)
    (hj : c a 1 ∈ (P.chart j).source) :
    reading M i (fun q => c q 0) a v w = reading M j (fun q => c q 1) a v w := by
  have all (r : ℝ) (hr : r ∈ timeInterval) : ∀ᶠ q in 𝓝 a, Plot P (fun y => c y r) q := by
    filter_upwards [h0] with q hq
    exact smoothLift (θ := fun _ : Q => 0) contDiff_const.contDiffAt
      (fixedFamily hg q) c hc hq r hr
  let D := fun r k => reading M k (fun q => c q r) a v w
  let Good := fun r => ∀ k, c a r ∈ (P.chart k).source → D r k = D 0 i
  have compare (r : ℝ) (hr : r ∈ timeInterval) (k l : S × Y)
      (hk : c a r ∈ (P.chart k).source) (hl : c a r ∈ (P.chart l).source) :
      D r k = D r l :=
    readingChange M (all r hr).self_of_nhds (fun q => liftBase (hc q) r hr) k l hk hl v w
  have atChart (r : ℝ) (hr : r ∈ timeInterval) (k : S × Y)
      (hk : c a r ∈ (P.chart k).source) : Good r ↔ D r k = D 0 i := by
    exact ⟨fun H => H k hk,fun H l hl => (compare r hr l k hl hk).trans H⟩
  have initial : Good 0 := fun k hk => compare 0 timeZero k i hk hi
  have keep : ∀ r ∈ timeInterval, Good r := by
    refine propagateOnInterval timeConvex.isPreconnected Good ?_ timeZero initial
    intro p hp
    obtain ⟨k,hk⟩ := P.covers (c a p)
    obtain ⟨K,G,hK,hm,hcv,he⟩ := jointExtension hg c hc a p hp k hk (all p hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.mem_nhds hm),
      self_mem_nhdsWithin] with r hr ht
    have hkr := (he.self_of_nhds r ⟨hr,ht⟩).1
    have eq : D p k = D r k := localInvariant h c hc a v w k hK hcv G he
      (fun t htime => (all t htime).self_of_nhds) ⟨hm,hp⟩ ⟨hr,ht⟩
    rw [atChart p hp k hk,atChart r ht k hkr,eq]
  exact (keep 1 timeOne j hj).symm

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport
end
