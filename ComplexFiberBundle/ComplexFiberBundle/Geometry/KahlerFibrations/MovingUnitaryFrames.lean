import ComplexFiberBundle.Geometry.HolomorphicConnections.CoordinateRays
import ComplexFiberBundle.Geometry.KahlerFibrations.VerticalLieDerivativeInMovingCharts
import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryRadialTransport


/-! Li–Sheng, §4, Proposition 4.10. Read the two equations
of AssociatedKahler in moving unitary coordinates. We use these criteria to calculate the local real lift and its transition law. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
open NonlinearHodge.PaperGeometry.MovingVertical
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w
variable {ι : Type w} {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}

namespace Moving

variable {F G : TotalModel n m → TotalModel n m}
    {H : TotalModel n m → Coord n →L[ℝ] TotalModel n m}
    {p : TotalModel n m}

private def step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) (t : ℝ) : E := x + t • d

private lemma stepD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) : HasDerivAt (step x d) d 0 := by
  unfold step
  simpa only [one_smul, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)

private lemma along {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : E → W} {x : E}
    (hg : DifferentiableAt ℝ g x) (d : E) :
    HasDerivAt (fun t => g (step x d t)) (fderiv ℝ g x d) 0 := by
  have h : DifferentiableAt ℝ g (step x d 0) := by
    simpa only [step,zero_smul,add_zero] using hg
  simpa only [Function.comp_def,step,zero_smul,add_zero] using
    h.hasFDerivAt.comp_hasDerivAt 0 (stepD x d)

private lemma vertD (a : ChartAt F G H p) (u : Coord n) (v : Coord m) :
    let W := Z F G H p.1 u
    let e := (u,W p.2)
    let dv := fderiv ℝ W p.2 v
    HasDerivAt (fun t => vert F (step p e t) (step v dv t))
      (fderiv ℝ (fun z => H z u) (F p) (vert F p v)) 0 := by
  dsimp only
  have hd := (a.smoothF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h := (along hd (u,Z F G H p.1 u p.2)).clm_apply
    ((hasDerivAt_const (0 : ℝ) (0 : Coord n)).prodMk
      (stepD v (fderiv ℝ (Z F G H p.1 u) p.2 v)))
  have hL : fderiv ℝ (fun z => H z u) (F p) (vert F p v) =
      vert F p (fderiv ℝ (Z F G H p.1 u) p.2 v) +
      fderiv ℝ (fderiv ℝ F) p (u,Z F G H p.1 u p.2) (0,v) :=
    a.lift_derivative (differentiableAt_const u) v
  rw [hL,add_comm]
  simp only [step,zero_smul,add_zero] at h
  exact h

abbrev Reading (m : ℕ) := Coord m × Coord m × Coord m → ℝ × ℝ

/-- A fibre field kills both pulled-back tensors at y. -/
def KillsAt (R : Reading m) (W : Coord m → Coord m) (y : Coord m) : Prop :=
  ∀ v w, fderiv ℝ R (y,v,w) (W y, fderiv ℝ W y v, fderiv ℝ W y w) = 0

/-- Compute exactly the paired tensor derivative used by AssociatedKahler.
The two appearances of d²F are absorbed by the moving-chart lifting identity. -/
theorem transfer (a : ChartAt F G H p)
    (T : TotalModel n m × TotalModel n m × TotalModel n m → ℝ × ℝ)
    (R : Reading m)
    (hr : ∀ᶠ q in 𝓝 p, ∀ v w, T (F q,vert F q v,vert F q w) = R (q.2,v,w))
    (u : Coord n) (v w : Coord m)
    (hT : DifferentiableAt ℝ T (F p,vert F p v,vert F p w))
    (hR : DifferentiableAt ℝ R (p.2,v,w)) :
    let V := fun z => H z u
    let W := Z F G H p.1 u
    fderiv ℝ T (F p,vert F p v,vert F p w)
        (V (F p),fderiv ℝ V (F p) (vert F p v),fderiv ℝ V (F p) (vert F p w)) =
      fderiv ℝ R (p.2,v,w) (W p.2, fderiv ℝ W p.2 v, fderiv ℝ W p.2 w) := by
  let W := Z F G H p.1 u
  let e := (u,W p.2)
  let dv := fderiv ℝ W p.2
  let γ : ℝ → TotalModel n m × TotalModel n m × TotalModel n m :=
    fun t => (F (step p e t),vert F (step p e t) (step v (dv v) t),
      vert F (step p e t) (step w (dv w) t))
  have hF := along (a.smoothF.differentiableAt (by simp)) (u,Z F G H p.1 u p.2)
  rw [a.forward.self_of_nhds u] at hF
  have hγ := hF.prodMk ((vertD a u v).prodMk (vertD a u w))
  have eq : γ 0 = (F p,vert F p v,vert F p w) := by
    simp only [γ,step,zero_smul,add_zero]
  have ht : DifferentiableAt ℝ T (γ 0) := by rwa [eq]
  have ht' := ht.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [eq] at ht'
  have hr' := along hR (W p.2,dv v,dv w)
  apply ht'.unique
  apply hr'.congr_of_eventuallyEq
  have hp : Tendsto (step p e) (𝓝 0) (𝓝 p) := by
    simpa only [step,zero_smul,add_zero] using (stepD p e).continuousAt.tendsto
  filter_upwards [hp.eventually hr] with t ht
  exact ht (step v (dv v) t) (step w (dv w) t)

/-- A product chart over the chosen base chart. -/
def OverBase (G : TotalModel n m → TotalModel n m) (z : TotalModel n m) : Prop :=
  ∀ᶠ q in 𝓝 z, (G q).1 = q.1

private lemma vertical_iff (a : ChartAt F G H p) (hg : OverBase G (F p))
    (w : TotalModel n m) : w.1 = 0 ↔ ∃ v, w = vert F p v := by
  have h : proj G =ᶠ[𝓝 (F p)] Prod.fst := hg
  have he := a.kernel w
  rw [h.fderiv_eq] at he
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)) (F p) :=
    (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt
  rw [hf.fderiv] at he
  exact he

/-- Identification of the paired preservation tests, with no completeness
or infinitesimal Killing hypothesis on the connection. -/
theorem preserves_iff (a : ChartAt F G H p) (hg : OverBase G (F p))
    (M : FiberMetric P) (i : S × Y) (hz : F p ∈ (P.chart i).target)
    (R : Reading m)
    (hr : ∀ᶠ q in 𝓝 p, ∀ v w, tensor M i (F q,vert F q v,vert F q w) = R (q.2,v,w))
    (hR : ∀ v w, DifferentiableAt ℝ R (p.2,v,w)) :
    (∀ u : Coord n, ∀ v w : Coord m,
      let V := fun z => H z u
      fderiv ℝ (tensor M i) (F p,(0,v),(0,w))
        (V (F p),fderiv ℝ V (F p) (0,v),fderiv ℝ V (F p) (0,w)) = 0) ↔
    ∀ u : Coord n, KillsAt R (Z F G H p.1 u) p.2 := by
  have tr (u : Coord n) (v w : Coord m) :=
    transfer a (tensor M i) R hr u v w (tensorDiff M i _ hz) (hR v w)
  constructor
  · intro h u v w
    rw [← tr u v w]
    have hv := (vertical_iff a hg (vert F p v)).mpr ⟨v,rfl⟩
    have hw := (vertical_iff a hg (vert F p w)).mpr ⟨w,rfl⟩
    have ev : vert F p v = (0,(vert F p v).2) := Prod.ext hv rfl
    have ew : vert F p w = (0,(vert F p w).2) := Prod.ext hw rfl
    rw [ev,ew]
    exact h u _ _
  · intro h u v w
    obtain ⟨v',hv⟩ := (vertical_iff a hg (0,v)).mp rfl
    obtain ⟨w',hw⟩ := (vertical_iff a hg (0,w)).mp rfl
    dsimp only
    rw [hv,hw,tr u v' w']
    exact h u v' w'

/-- Vertical derivative of the trivialisation. -/
def vmap (F : TotalModel n m → TotalModel n m) (p : TotalModel n m) :
    Coord m →L[ℝ] Coord m :=
  (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).comp
    ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)))

/-- Anti-linear projection in real fibre coordinates. -/
def anti (J : Coord m →L[ℝ] Coord m) (W : Coord n → Coord m) (u : Coord n) :=
  (2 : ℝ)⁻¹ • (W u + J (W (Complex.I • u)))

/-- Dolbeault coefficient of the product connection seen in the given chart. -/
def trivial (F : TotalModel n m → TotalModel n m) (p : TotalModel n m)
    (J : Coord m →L[ℝ] Coord m) :=
  anti J (fun u => (fderiv ℝ F p (u,0)).2)

/-- The dbar coefficient is affine in a moving unitary frame. The
inhomogeneous term is exactly the dbar coefficient of the product connection. -/
theorem anti_change (a : ChartAt F G H p)
    (J K : Coord m →L[ℝ] Coord m)
    (hJ : ∀ z, vmap F p (K z) = J (vmap F p z)) (u : Coord n) :
    anti J (fun b => (H (F p) b).2) u =
      trivial F p J u + vmap F p (anti K (fun b => Z F G H p.1 b p.2) u) := by
  have hs (b : Coord n) : (H (F p) b).2 =
      (fderiv ℝ F p (b,0)).2 + vmap F p (Z F G H p.1 b p.2) := by
    rw [← a.forward.self_of_nhds b]
    have he (y : Coord m) : (b,y) = (b,(0 : Coord m)) + ((0 : Coord n),y) := by
      simp only [Prod.mk_add_mk,add_zero,zero_add]
    rw [he,map_add]
    rfl
  simp only [anti,trivial,hs,map_add,map_smul,hJ,smul_add]
  abel

/-- Local equations of a unitary trivialisation in an adapted total chart i
and a chart j of the fixed reference fibre, with base coordinate s₀. -/
structure Frame (M : FiberMetric P) (i j : S × Y) (s₀ : Coord n)
    (F G : TotalModel n m → TotalModel n m) (p : TotalModel n m) : Prop where
  target : F p ∈ (P.chart i).target
  smoothF : ContDiffAt ℝ 2 F p
  smoothG : ContDiffAt ℝ 2 G (F p)
  gf : ∀ᶠ q in 𝓝 p, G (F q) = q
  fg : ∀ᶠ z in 𝓝 (F p), F (G z) = z
  over : OverBase G (F p)
  reference : (s₀,p.2) ∈ (P.chart j).target
  unitary : ∀ᶠ q in 𝓝 p,
    (∀ v, vmap F q (P.J j (s₀,q.2) v) = P.J i (F q) (vmap F q v)) ∧
    (∀ v w, M.form i (F q) (vmap F q v) (vmap F q w) = M.form j (s₀,q.2) v w)

variable {i j : S × Y} {s₀ : Coord n}

private lemma projection (P : ComplexBundle n m Y f) (i : S × Y)
    (x : X) (hx : x ∈ (P.chart i).source) :
    P.projectionD i x = ContinuousLinearMap.fst ℝ (Coord n) (Coord m) := by
  have he : (fun z => chartAt (Coord n) i.1 (f ((P.chart i).symm z))) =ᶠ[𝓝 (P.chart i x)]
      ⇑(ContinuousLinearMap.fst ℝ (Coord n) (Coord m)) := by
    filter_upwards [(P.chart i).open_target.mem_nhds ((P.chart i).map_source hx)] with z hz
    have h := P.chart_eq i _ ((P.chart i).map_target hz)
    rw [(P.chart i).right_inv hz] at h
    exact congrArg Prod.fst h.symm
  unfold ComplexBundle.projectionD
  rw [he.fderiv_eq]
  exact (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt.fderiv

lemma Frame.chart (a : Frame M i j s₀ F G p) (A : OneZeroConnection P) :
    ChartAt F G (A.toReal.lift i) p := by
  refine ⟨a.smoothF,a.smoothG,?_,a.gf,a.fg,?_⟩
  · have h := A.smooth i _ ((P.chart i).map_target a.target)
    rw [(P.chart i).right_inv a.target] at h
    let L : LiftMatrix n m →ₗ[ℝ] (Coord n →L[ℝ] TotalModel n m) :=
      { toFun := realBlock
        map_add' := by intros; apply ContinuousLinearMap.ext; intro; rfl
        map_smul' := by intros; apply ContinuousLinearMap.ext; intro; rfl }
    exact L.toContinuousLinearMap.differentiableAt.comp _ (h.differentiableAt (by simp))
  · have he : proj G =ᶠ[𝓝 (F p)] ⇑(ContinuousLinearMap.fst ℝ (Coord n) (Coord m)) :=
      a.over
    filter_upwards [eventually_eventually_nhds.mpr he,
      (P.chart i).open_target.mem_nhds a.target] with z hz ht
    intro u
    have h := A.toReal.projects i _ ((P.chart i).map_target ht) u
    rw [projection P i _ ((P.chart i).map_target ht), (P.chart i).right_inv ht] at h
    have h' : proj G =ᶠ[𝓝 z] ⇑(ContinuousLinearMap.fst ℝ (Coord n) (Coord m)) := hz
    rw [h'.fderiv_eq, (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt.fderiv]
    exact h

/-- The actual reference fibre readings in the real slice of chart j. -/
def sliceReading (M : FiberMetric P) (j : S × Y) (s₀ : Coord n) : Reading m :=
  fun q => tensor M j ((s₀,q.1),(0,q.2.1),(0,q.2.2))

lemma Frame.pull (a : Frame M i j s₀ F G p) :
    ∀ᶠ q in 𝓝 p, ∀ v w,
      tensor M i (F q,vert F q v,vert F q w) = sliceReading M j s₀ (q.2,v,w) := by
  filter_upwards [a.unitary] with q h
  intro v w
  apply Prod.ext
  · exact h.2 v w
  · change M.form i (F q) (vmap F q v) (P.J i (F q) (vmap F q w)) =
      M.form j (s₀,q.2) v (P.J j (s₀,q.2) w)
    rw [← h.1 w, h.2]

lemma Frame.sliceDiff (a : Frame M i j s₀ F G p) (v w : Coord m) :
    DifferentiableAt ℝ (sliceReading M j s₀) (p.2,v,w) := by
  let x := (p.2,v,w)
  have hi : DifferentiableAt ℝ (fun t : Coord m × Coord m × Coord m => t) x :=
    differentiableAt_id
  have hp := ((differentiableAt_const s₀).prodMk hi.fst).prodMk
    (((differentiableAt_const (0 : Coord n)).prodMk hi.snd.fst).prodMk
      ((differentiableAt_const (0 : Coord n)).prodMk hi.snd.snd))
  exact (tensorDiff M j _ a.reference).comp x hp

/-- The original two equations of AssociatedKahler, at a single point. -/
def Equations (M : FiberMetric P) (d : DbarCoefficients n m S Y)
    (A : OneZeroConnection P) (i : S × Y) (z : TotalModel n m) : Prop :=
  (∀ b, d i z b = (2 : ℝ)⁻¹ •
    ((field A i b z).2 + P.J i z (field A i (Complex.I • b) z).2)) ∧
  (∀ u : Coord n, ∀ v w : Coord m,
    let V := field A i u
    fderiv ℝ (tensor M i) (z,(0,v),(0,w))
      (V z,fderiv ℝ V z (0,v),fderiv ℝ V z (0,w)) = 0)

theorem equations_iff (M : FiberMetric P) (d : DbarCoefficients n m S Y)
    (A : OneZeroConnection P) :
    AssociatedKahler M d A ↔ ∀ i, ∀ z ∈ (P.chart i).target, Equations M d A i z := by
  exact ⟨fun h i z hz => ⟨h.induces i z hz,h.preserves i z hz⟩,
    fun h => ⟨fun i z hz => (h i z hz).1, fun i z hz => (h i z hz).2⟩⟩

/-- Real fibre field in the moving unitary frame. -/
def relativeField (A : OneZeroConnection P) (i : S × Y)
    (F G : TotalModel n m → TotalModel n m) :=
  Z F G (A.toReal.lift i)

/-- Both directions of the local criterion in radial transport coordinates. -/
theorem Frame.criterion (a : Frame M i j s₀ F G p)
    (d : DbarCoefficients n m S Y) (A : OneZeroConnection P) :
    Equations M d A i (F p) ↔
      (∀ b, d i (F p) b - trivial F p (P.J i (F p)) b =
        vmap F p (anti (P.J j (s₀,p.2)) (fun u => relativeField A i F G p.1 u p.2) b)) ∧
      (∀ u, KillsAt (sliceReading M j s₀) (relativeField A i F G p.1 u) p.2) := by
  have c := a.chart A
  refine and_congr ?_ (preserves_iff c a.over M i a.target _ a.pull a.sliceDiff)
  apply forall_congr'
  intro b
  have ha := anti_change c (P.J i (F p)) (P.J j (s₀,p.2)) a.unitary.self_of_nhds.1 b
  change (d i (F p) b = anti (P.J i (F p)) (fun u => (A.toReal.lift i (F p) u).2) b) ↔ _
  rw [ha,sub_eq_iff_eq_add,add_comm]
  rfl

/-- The complex span need not be a direct sum. Its witnesses are two
smooth real fields, half the horizontal lifts in directions u and iu. -/
theorem realPair (a : Frame M i j s₀ F G p)
    {A : OneZeroConnection P} (h : AssociatedKahler M d A) (u : Coord n) :
    let V := relativeField A i F G p.1 u
    let W := relativeField A i F G p.1 (Complex.I • u)
    KillsAt (sliceReading M j s₀) V p.2 ∧
    KillsAt (sliceReading M j s₀) W p.2 ∧
    d i (F p) u - trivial F p (P.J i (F p)) u =
      vmap F p ((2 : ℝ)⁻¹ • (V p.2 + P.J j (s₀,p.2) (W p.2))) := by
  have he := (a.criterion d A).mp ((equations_iff M d A).mp h i (F p) a.target)
  exact ⟨he.2 u, he.2 (Complex.I • u),he.1 u⟩


/-- Pull the vertical Dolbeault difference all the way back to the
reference fibre, including the inhomogeneous contribution of dF. -/
def coefficient (P : ComplexBundle n m Y f) (d : DbarCoefficients n m S Y)
    (i : S × Y) (F G : TotalModel n m → TotalModel n m)
    (p : TotalModel n m) (u : Coord n) : Coord m :=
  vmap G (F p) (d i (F p) u - trivial F p (P.J i (F p)) u)

theorem Frame.inverse (a : Frame M i j s₀ F G p) (A : OneZeroConnection P)
    (v : Coord m) : vmap G (F p) (vmap F p v) = v := by
  have c := a.chart A
  have hv := (vertical_iff c a.over (vert F p v)).mpr ⟨v,rfl⟩
  have eq : (0,vmap F p v) = fderiv ℝ F p (0,v) := Prod.ext hv.symm rfl
  change (fderiv ℝ G (F p) (0,vmap F p v)).2 = v
  rw [eq,c.backward.self_of_nhds (0,v)]

/-- The anti-linear coefficient lies in the complex span of the two
infinitesimal isometries induced by the real horizontal lifts of u and iu. -/
theorem coefficientPair (a : Frame M i j s₀ F G p)
    {A : OneZeroConnection P} (h : AssociatedKahler M d A) (u : Coord n) :
    let V := relativeField A i F G p.1 u
    let W := relativeField A i F G p.1 (Complex.I • u)
    DifferentiableAt ℝ V p.2 ∧ DifferentiableAt ℝ W p.2 ∧
    KillsAt (sliceReading M j s₀) V p.2 ∧
    KillsAt (sliceReading M j s₀) W p.2 ∧
    coefficient P d i F G p u = (2 : ℝ)⁻¹ • (V p.2 + P.J j (s₀,p.2) (W p.2)) := by
  obtain ⟨hv,hw,he⟩ := realPair a h u
  exact ⟨(a.chart A).dZ u,(a.chart A).dZ (Complex.I • u),hv,hw,
    (congrArg (vmap G (F p)) he).trans (a.inverse A _)⟩

variable {o c : S} {U : CoordinateBall n c}

/-- Two points of the reference fibre in a common adapted chart agree
when their vertical coordinates agree. -/
private lemma fiberCoord_injective (P : ComplexBundle n m Y f) (j : S × Y)
    (a b : FiberAt f o) (ha : a.val ∈ (P.chart j).source)
    (hb : b.val ∈ (P.chart j).source)
    (he : (P.chart j a.val).2 = (P.chart j b.val).2) : a = b := by
  apply Subtype.ext
  apply (P.chart j).injOn ha hb
  apply Prod.ext
  · rw [P.chart_eq j _ ha, P.chart_eq j _ hb, a.property, b.property] <;> rfl
  · exact he

/-- Li–Sheng, Proposition 4.10, converse. The moving product coordinates
of a smooth bundle equivalence are locally inverse. The coordinate
representatives may be extended arbitrarily outside their chart domains.
Smoothness and the unitary vertical derivative are separate frame conditions. -/
theorem familyLocalInverse
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (i j : S × Y) (p : TotalModel n m)
    (b : Coord n → U.coord.source) (y : Coord m → FiberAt f o)
    (r : TotalModel n m → {x : X // f x ∈ U.coord.source})
    (hb : ∀ᶠ t in 𝓝 p.1, chartAt (Coord n) i.1 (b t).val = t)
    (hy : ∀ᶠ t in 𝓝 p.2, (y t).val ∈ (P.chart j).source ∧
      (P.chart j (y t).val).2 = t)
    (hf : ∀ᶠ t in 𝓝 p, (e (b t.1,y t.2)).val ∈ (P.chart i).source) :
    let F : TotalModel n m → TotalModel n m :=
      fun t => P.chart i (e (b t.1,y t.2)).val
    let G : TotalModel n m → TotalModel n m :=
      fun t => (t.1,(P.chart j (e.symm (r t)).2.val).2)
    ContinuousAt F p → Tendsto G (𝓝 (F p)) (𝓝 p) →
    (∀ᶠ t in 𝓝 (F p), (r t).val ∈ (P.chart i).source ∧
      P.chart i (r t).val = t ∧ (b t.1).val = f (r t).val) →
    (∀ᶠ t in 𝓝 (F p), (e.symm (r t)).2.val ∈ (P.chart j).source) →
    (∀ᶠ t in 𝓝 p, G (F t) = t) ∧
    (∀ᶠ t in 𝓝 (F p), F (G t) = t) ∧ OverBase G (F p) := by
  intro F G cf cg hr hg
  have hbt : ∀ᶠ t in 𝓝 p, chartAt (Coord n) i.1 (b t.1).val = t.1 :=
    (show ContinuousAt (@Prod.fst (Coord n) (Coord m)) p from
      continuousAt_fst).eventually hb
  have hyt : ∀ᶠ t in 𝓝 p, (y t.2).val ∈ (P.chart j).source ∧
      (P.chart j (y t.2).val).2 = t.2 :=
    (show ContinuousAt (@Prod.snd (Coord n) (Coord m)) p from
      continuousAt_snd).eventually hy
  refine ⟨?_,?_,Eventually.of_forall (fun _ => rfl)⟩
  · filter_upwards [cf.eventually hr,hf,hbt,hyt] with t hrt hft hbt' hyt'
    have eq : r (F t) = e (b t.1,y t.2) :=
      Subtype.ext ((P.chart i).injOn hrt.1 hft hrt.2.1)
    unfold G
    rw [eq,e.symm_apply_apply]
    apply Prod.ext
    · change (P.chart i (e (b t.1,y t.2)).val).1 = t.1
      rw [P.chart_eq i _ hft,hs.1 (b t.1,y t.2)]
      exact hbt'
    · exact hyt'.2
  · filter_upwards [hr,hg,cg.eventually hyt] with t hrt hgt hyt'
    have hbase : f (r t).val = (e.symm (r t)).1.val := by
      have h := hs.1 (e.symm (r t))
      rw [e.apply_symm_apply] at h
      exact h
    have eq : (b (G t).1,y (G t).2) = e.symm (r t) := by
      apply Prod.ext
      · exact Subtype.ext (hrt.2.2.trans hbase)
      · exact fiberCoord_injective P j (y (G t).2) (e.symm (r t)).2
          hyt'.1 hgt hyt'.2
    unfold F
    rw [eq,e.apply_symm_apply]
    exact hrt.2.1

end Moving
end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
open NonlinearHodge.PaperGeometry.MovingVertical
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {o c s : S} {U : CoordinateBall n c}

/-- Li–Sheng, Proposition 4.10, converse. Restriction of the derivative
of a moving product chart to a vertical tangent agrees with the derivative
of the corresponding fibre map. This gives both unitary identities in Frame. -/
theorem familyVertical
    (T : FiberAt f o → FiberAt f s) (hT : IsUnitary M T)
    (i j : S × Y) (s₀ : Coord n) (p : TotalModel n m)
    (y : Coord m → FiberAt f o) (F : TotalModel n m → TotalModel n m)
    (hy : ∀ᶠ v in 𝓝 p.2, (y v).val ∈ (P.chart j).source ∧
      P.chart j (y v).val = (s₀,v))
    (hi : (T (y p.2)).val ∈ (P.chart i).source)
    (hf : ∀ v, F (p.1,v) = P.chart i (T (y v)).val)
    (hd : DifferentiableAt ℝ F p) :
    (∀ a, vmap F p (P.J j (s₀,p.2) a) = P.J i (F p) (vmap F p a)) ∧
    (∀ a b, M.form i (F p) (vmap F p a) (vmap F p b) =
      M.form j (s₀,p.2) a b) := by
  have hcenter := hy.self_of_nhds
  have ht := hT (y p.2) j i hcenter.1 hi
  dsimp only at ht
  rw [hcenter.2] at ht
  have hin : HasFDerivAt (fun v : Coord m => ((0 : Coord n),v))
      (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)) p.2 :=
    (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)).hasFDerivAt
  have he : HasFDerivAt (fun v : Coord m => (p.1,v))
      (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)) p.2 := by
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using
      hin.const_add (p.1,(0 : Coord m))
  have hrestrict : HasFDerivAt (fun v => (F (p.1,v)).2) (vmap F p) p.2 := by
    exact (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).hasFDerivAt.comp
      p.2 (hd.hasFDerivAt.comp p.2 he)
  have heq : (fun v => (F (p.1,v)).2) =ᶠ[𝓝 p.2]
      (fun v => (P.chart i (T (slice P (y p.2) j v)).val).2) := by
    filter_upwards [hy] with v hv
    have hm : ((P.chart j (y p.2).val).1,v) ∈ (P.chart j).target := by
      rw [hcenter.2]
      have h := (P.chart j).map_source hv.1
      rw [hv.2] at h
      exact h
    have hs := sliceChart P (y p.2) j hcenter.1 v hm
    rw [hcenter.2] at hs
    have key : y v = slice P (y p.2) j v :=
      Subtype.ext ((P.chart j).injOn hv.1 hs.1 (hv.2.trans hs.2.symm))
    rw [hf v,key]
  have hD : vmap F p = fiberD P T (y p.2) j i :=
    hrestrict.unique (ht.1.congr_of_eventuallyEq heq)
  have hp : F p = P.chart i (T (y p.2)).val := hf p.2
  rw [hD,hp]
  exact ht.2

/-- Forward smoothness and the vertical unitary equations for the product
coordinates of a smooth family of fibre isometries. The inverse coordinates
and the global construction of the atlas remain separate. -/
theorem familyForward
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (i j : S × Y) (s₀ : Coord n) (p : TotalModel n m)
    (b : Coord n → U.coord.source) (y : Coord m → FiberAt f o)
    (hb : ∀ᶠ t in 𝓝 p.1, (b t).val ∈ (chartAt (Coord n) i.1).source ∧
      chartAt (Coord n) i.1 (b t).val = t)
    (hy : ∀ᶠ v in 𝓝 p.2, (y v).val ∈ (P.chart j).source ∧
      P.chart j (y v).val = (s₀,v))
    (hi : (e (b p.1,y p.2)).val ∈ (P.chart i).source) :
    let F : TotalModel n m → TotalModel n m :=
      fun t => P.chart i (e (b t.1,y t.2)).val
    ∀ᶠ q in 𝓝 p, (e (b q.1,y q.2)).val ∈ (P.chart i).source ∧
      ContDiffAt ℝ ∞ F q ∧
      (∀ a, vmap F q (P.J j (s₀,q.2) a) = P.J i (F q) (vmap F q a)) ∧
      (∀ a b', M.form i (F q) (vmap F q a) (vmap F q b') =
        M.form j (s₀,q.2) a b') := by
  intro F
  have hfst : ContinuousAt (@Prod.fst (Coord n) (Coord m)) p := continuousAt_fst
  have hsnd : ContinuousAt (@Prod.snd (Coord n) (Coord m)) p := continuousAt_snd
  have hb' := hfst.eventually hb
  have hy' := hsnd.eventually hy
  have hplot : ∀ᶠ q in 𝓝 p,
      Plot P (fun t : TotalModel n m => (e (b t.1,y t.2)).val) q := by
    filter_upwards [eventually_eventually_nhds.mpr hb',
      eventually_eventually_nhds.mpr hy'] with q hB hY
    refine hs.2.1 (TotalModel n m) (fun t => b t.1) (fun t => y t.2) q ?_ ?_
    · have hq := hB.self_of_nhds
      have hc := (U.compatible i.1 (b q.1).val (b q.1).property hq.1).2.1
      rw [hq.2] at hc
      have hd : ContDiffAt ℝ ∞ (fun t : TotalModel n m => t.1) q :=
        contDiff_fst.contDiffAt
      apply (hc.comp q hd).congr_of_eventuallyEq
      filter_upwards [hB] with t ht
      have hleft := (chartAt (Coord n) i.1).left_inv ht.1
      rw [ht.2] at hleft
      exact congrArg U.coord hleft.symm
    · refine plotOfChart (P := P) (i := j) (hY.mono fun t ht => ht.1) ?_
      have hd : ContDiff ℝ ∞ (fun t : TotalModel n m => (s₀,t.2)) :=
        contDiff_const.prodMk contDiff_snd
      exact hd.contDiffAt.congr_of_eventuallyEq (hY.mono fun t ht => ht.2)
  have hsrc := hplot.self_of_nhds.1.eventually
    ((P.chart i).open_source.eventually_mem hi)
  filter_upwards [hplot,hsrc,hsnd.eventually (eventually_eventually_nhds.mpr hy)]
    with q hq hqi hqy
  have hd : ContDiffAt ℝ ∞ F q := hq.2 i hqi
  refine ⟨hqi,hd,?_⟩
  refine familyVertical (T (b q.1)) (hu (b q.1)) i j s₀ q y F hqy ?_ ?_
    (hd.differentiableAt (by simp))
  · rw [← he]
    exact hqi
  · intro v
    change P.chart i (e (b q.1,y v)).val = P.chart i (T (b q.1) (y v)).val
    rw [he]

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {o c : S} {U : CoordinateBall n c}

/-- The inverse adapted chart takes values in the restricted total space
near the chosen point. Its extension elsewhere is immaterial. -/
private theorem inverseSection (P : ComplexBundle n m Y f)
    (U : CoordinateBall n c) (i : S × Y)
    (x : {x : X // f x ∈ U.coord.source})
    (hi : x.val ∈ (P.chart i).source)
    (b : Coord n → U.coord.source)
    (hb : ∀ᶠ t in 𝓝 (P.chart i x.val).1,
      (b t).val ∈ (chartAt (Coord n) i.1).source ∧
      chartAt (Coord n) i.1 (b t).val = t) :
    ∃ r : TotalModel n m → {x : X // f x ∈ U.coord.source},
      ∀ᶠ t in 𝓝 (P.chart i x.val), (r t).val ∈ (P.chart i).source ∧
        P.chart i (r t).val = t ∧ (b t.1).val = f (r t).val := by
  classical
  let r : TotalModel n m → {x : X // f x ∈ U.coord.source} := fun t =>
    if h : f ((P.chart i).symm t) ∈ U.coord.source then
      ⟨(P.chart i).symm t,h⟩ else x
  refine ⟨r,?_⟩
  have hfst : ContinuousAt (@Prod.fst (Coord n) (Coord m))
      (P.chart i x.val) := continuousAt_fst
  filter_upwards [(P.chart i).open_target.eventually_mem
    ((P.chart i).map_source hi),hfst.eventually hb] with t ht hbt
  have hx := (P.chart i).map_target ht
  have he := (P.chart i).right_inv ht
  have hbase : (b t.1).val = f ((P.chart i).symm t) := by
    apply (chartAt (Coord n) i.1).injOn hbt.1 (P.inBase i _ hx)
    exact hbt.2.trans (congrArg Prod.fst (he.symm.trans (P.chart_eq i _ hx)))
  have hm : f ((P.chart i).symm t) ∈ U.coord.source := by
    rw [← hbase]
    exact (b t.1).property
  have hr : (r t).val = (P.chart i).symm t := by
    unfold r
    rw [dite_eq_left hm]
  rw [hr]
  exact ⟨hx,he,hbase⟩

/-- Inverse smoothness follows by testing the inverse bundle equivalence
on the inverse adapted chart, viewed as a smooth plot. -/
theorem familyBackward
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (i j : S × Y) (z : TotalModel n m)
    (r : TotalModel n m → {x : X // f x ∈ U.coord.source})
    (hr : ∀ᶠ t in 𝓝 z, (r t).val ∈ (P.chart i).source ∧
      P.chart i (r t).val = t)
    (hj : (e.symm (r z)).2.val ∈ (P.chart j).source) :
    let G : TotalModel n m → TotalModel n m :=
      fun t => (t.1,(P.chart j (e.symm (r t)).2.val).2)
    ContDiffAt ℝ ∞ G z ∧
      (∀ᶠ t in 𝓝 z, (e.symm (r t)).2.val ∈ (P.chart j).source) := by
  intro G
  have hp : Plot P (fun t => (r t).val) z := by
    refine plotOfChart (P := P) (i := i) (hr.mono fun t ht => ht.1) ?_
    have hd : ContDiffAt ℝ ∞ (fun t : TotalModel n m => t) z :=
      contDiff_id.contDiffAt
    exact hd.congr_of_eventuallyEq (hr.mono fun t ht => ht.2)
  have h := (hs.2.2 (TotalModel n m) r z hp).2
  have hd : ContDiffAt ℝ ∞ (fun t : TotalModel n m => t.1) z :=
    contDiff_fst.contDiffAt
  exact ⟨hd.prodMk (h.2 j hj).snd,
    h.1.eventually ((P.chart j).open_source.eventually_mem hj)⟩

/-- Li–Sheng, Proposition 4.10, converse. A smooth family of unitary
fibre maps gives the moving frame needed by the local coefficient criterion.
The base and reference fibre parametrisations are local chart inverses.
Constructing the atlas and the forward global connection remain separate. -/
theorem frameOfFamily
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (i j : S × Y) (s₀ : Coord n) (p : TotalModel n m)
    (b : Coord n → U.coord.source) (y : Coord m → FiberAt f o)
    (hb : ∀ᶠ t in 𝓝 p.1, (b t).val ∈ (chartAt (Coord n) i.1).source ∧
      chartAt (Coord n) i.1 (b t).val = t)
    (hy : ∀ᶠ v in 𝓝 p.2, (y v).val ∈ (P.chart j).source ∧
      P.chart j (y v).val = (s₀,v))
    (hi : (e (b p.1,y p.2)).val ∈ (P.chart i).source) :
    let F : TotalModel n m → TotalModel n m :=
      fun t => P.chart i (e (b t.1,y t.2)).val
    ∃ G : TotalModel n m → TotalModel n m,
      Frame M i j s₀ F G p ∧ ContDiffAt ℝ ∞ F p ∧ ContDiffAt ℝ ∞ G (F p) := by
  intro F
  have hf := familyForward e hs T he hu i j s₀ p b y hb hy hi
  have hdF : ContDiffAt ℝ ∞ F p := hf.self_of_nhds.2.1
  have hz : (F p).1 = p.1 := by
    change (P.chart i (e (b p.1,y p.2)).val).1 = p.1
    rw [P.chart_eq i _ hi,hs.1 (b p.1,y p.2)]
    exact hb.self_of_nhds.2
  have hb0 : ∀ᶠ t in 𝓝 (F p).1,
      (b t).val ∈ (chartAt (Coord n) i.1).source ∧
      chartAt (Coord n) i.1 (b t).val = t := by
    rw [hz]
    exact hb
  obtain ⟨r,hr⟩ := inverseSection P U i (e (b p.1,y p.2)) hi b hb0
  let G : TotalModel n m → TotalModel n m :=
    fun t => (t.1,(P.chart j (e.symm (r t)).2.val).2)
  have h0 := hr.self_of_nhds
  have er : r (F p) = e (b p.1,y p.2) :=
    Subtype.ext ((P.chart i).injOn h0.1 hi h0.2.1)
  have ey : e.symm (r (F p)) = (b p.1,y p.2) := by
    rw [er,e.symm_apply_apply]
  have hj : (e.symm (r (F p))).2.val ∈ (P.chart j).source := by
    rw [ey]
    exact hy.self_of_nhds.1
  have hg := familyBackward e hs i j (F p) r
    (hr.mono fun t ht => ⟨ht.1,ht.2.1⟩) hj
  have hdG : ContDiffAt ℝ ∞ G (F p) := hg.1
  have hgp : G (F p) = p := by
    unfold G
    rw [ey]
    have hsecond := congrArg Prod.snd hy.self_of_nhds.2
    exact Prod.ext hz hsecond
  have cg := hdG.continuousAt.tendsto
  rw [hgp] at cg
  have hInv := familyLocalInverse e hs i j p b y r
    (hb.mono fun t ht => ht.2)
    (hy.mono fun t ht => ⟨ht.1,congrArg Prod.snd ht.2⟩)
    (hf.mono fun t ht => ht.1) hdF.continuousAt cg hr hg.2
  have href := (P.chart j).map_source hy.self_of_nhds.1
  rw [hy.self_of_nhds.2] at href
  refine ⟨G,?_,hdF,hdG⟩
  exact ⟨(P.chart i).map_source hi,hdF.of_le (by norm_num),
    hdG.of_le (by norm_num),hInv.1,hInv.2.1,hInv.2.2,href,
    hf.mono fun q hq => hq.2.2⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {A : OneZeroConnection P} {o c : S} {U : CoordinateBall n c}

/-- The inverse base coordinate, extended by the centre of the ball
outside the domain where it takes values in the ball. -/
def baseParam (U : CoordinateBall n c) (k : S) (t : Coord n) : U.coord.source := by
  classical
  exact if h : (chartAt (Coord n) k).symm t ∈ U.coord.source then
    ⟨(chartAt (Coord n) k).symm t,h⟩ else ⟨c,U.center⟩

private lemma baseParam_near (U : CoordinateBall n c) (k : S)
    (a : U.coord.source) (ha : a.val ∈ (chartAt (Coord n) k).source) :
    baseParam U k (chartAt (Coord n) k a.val) = a ∧
    ∀ᶠ t in 𝓝 (chartAt (Coord n) k a.val),
      (baseParam U k t).val ∈ (chartAt (Coord n) k).source ∧
      chartAt (Coord n) k (baseParam U k t).val = t := by
  classical
  let C := chartAt (Coord n) k
  have hm : C.symm (C a.val) ∈ U.coord.source := by
    rw [C.left_inv ha]
    exact a.property
  have hn : ∀ᶠ t in 𝓝 (C a.val), C.symm t ∈ U.coord.source :=
    (C.symm.continuousAt (C.map_source ha)).eventually
      (U.coord.open_source.eventually_mem hm)
  have he (t : Coord n) (ht : C.symm t ∈ U.coord.source) :
      (baseParam U k t).val = C.symm t := by
    unfold baseParam
    rw [dite_eq_left ht]
  constructor
  · exact Subtype.ext ((he _ hm).trans (C.left_inv ha))
  · filter_upwards [hn,C.open_target.eventually_mem (C.map_source ha)] with t ht hC
    rw [he t ht]
    exact ⟨C.map_target hC,C.right_inv hC⟩

/-- Product coordinates of a family of fibre maps, using the actual
adapted slice of the reference fibre. -/
def familyChart (P : ComplexBundle n m Y f) (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (i j : S × Y) (x : FiberAt f o) (t : TotalModel n m) : TotalModel n m :=
  P.chart i (e (baseParam U i.1 t.1,slice P x j t.2)).val

/-- Every point of a unitary family admits the moving frame, with no
preselected local coordinate inverses required from the caller. -/
theorem familyFrameAt
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source) :
    let p : TotalModel n m := (chartAt (Coord n) i.1 a.val,(P.chart j x.val).2)
    let F := familyChart P U e i j x
    F p = P.chart i (e (a,x)).val ∧
    ∃ G : TotalModel n m → TotalModel n m,
      Frame M i j (P.chart j x.val).1 F G p ∧
      ContDiffAt ℝ ∞ F p ∧ ContDiffAt ℝ ∞ G (F p) := by
  intro p F
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have h := P.inBase i _ hi
    rw [hs.1 (a,x)] at h
    exact h
  obtain ⟨hbase,hb⟩ := baseParam_near U i.1 a ha
  have hcenter : (baseParam U i.1 p.1,slice P x j p.2) = (a,x) :=
    Prod.ext hbase (sliceCenter P x j hj)
  have hi' : (e (baseParam U i.1 p.1,slice P x j p.2)).val ∈
      (P.chart i).source := by
    rw [hcenter]
    exact hi
  have hd : ContDiff ℝ ∞ (fun v : Coord m => ((P.chart j x.val).1,v)) :=
    contDiff_const.prodMk contDiff_id
  have hn : ∀ᶠ v in 𝓝 p.2, ((P.chart j x.val).1,v) ∈ (P.chart j).target :=
    hd.continuous.continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hj))
  have hy : ∀ᶠ v in 𝓝 p.2, (slice P x j v).val ∈ (P.chart j).source ∧
      P.chart j (slice P x j v).val = ((P.chart j x.val).1,v) :=
    hn.mono fun v hv => sliceChart P x j hj v hv
  constructor
  · change P.chart i (e (baseParam U i.1 p.1,slice P x j p.2)).val = _
    rw [hcenter]
  · exact frameOfFamily e hs T he hu i j (P.chart j x.val).1 p
      (baseParam U i.1) (slice P x j) hb hy hi'

/-- Li–Sheng, Proposition 4.10, converse. On a radial trivialisation the
pulled-back Dolbeault difference is half the sum of the real horizontal
field and J applied to the horizontal field in the imaginary direction.
Both fields annihilate the reference metric and form in slice coordinates.
Passing from these local readings to global reference-fibre fields and
constructing the connection in the forward direction remain separate. -/
theorem radialPair [ConnectedSpace S]
    (h : AssociatedKahler M d A) (H : CompleteConnection A)
    (σ : Route n o c) (U : CoordinateBall n c) :
    ∃ e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source},
      SmoothBundleEquiv P U e ∧
      (∀ a x, (e (a,x)).val = (parallel H (U.radial a) (walk H σ x)).val) ∧
      (∀ a : U.coord.source, IsUnitary M ((walk H σ).trans (parallel H (U.radial a)))) ∧
      ∀ (a : U.coord.source) (x : FiberAt f o) (i j : S × Y),
        (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
        let p : TotalModel n m := (chartAt (Coord n) i.1 a.val,(P.chart j x.val).2)
        let F := familyChart P U e i j x
        let s₀ := (P.chart j x.val).1
        F p = P.chart i (e (a,x)).val ∧
        ∃ G : TotalModel n m → TotalModel n m,
          Frame M i j s₀ F G p ∧ ContDiffAt ℝ ∞ F p ∧ ContDiffAt ℝ ∞ G (F p) ∧
          ∀ u : Coord n,
            let V := relativeField A i F G p.1 u
            let W := relativeField A i F G p.1 (Complex.I • u)
            DifferentiableAt ℝ V p.2 ∧ DifferentiableAt ℝ W p.2 ∧
            KillsAt (sliceReading M j s₀) V p.2 ∧
            KillsAt (sliceReading M j s₀) W p.2 ∧
            coefficient P d i F G p u =
              (2 : ℝ)⁻¹ • (V p.2 + P.J j (s₀,p.2) (W p.2)) := by
  obtain ⟨e,hs,he,_,hu⟩ := smoothUnitaryRadialTransport h H σ U
  refine ⟨e,hs,he,hu,?_⟩
  intro a x i j hi hj p F s₀
  let T : ∀ t : U.coord.source, FiberAt f o → FiberAt f t.val :=
    fun t => (walk H σ).trans (parallel H (U.radial t))
  obtain ⟨h0,G,hframe,hF,hG⟩ :=
    familyFrameAt (M := M) e hs T he hu a x i j hi hj
  refine ⟨h0,G,hframe,hF,hG,?_⟩
  intro u
  exact coefficientPair hframe h u

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NonlinearHodge.PaperGeometry.MovingVertical
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {i j i' j' : S × Y} {s₀ s₁ : Coord n}
  {F G F' G' : TotalModel n m → TotalModel n m} {p : TotalModel n m}

/-- Li–Sheng, Proposition 4.10, converse. The real horizontal field in a
smooth unitary product frame is jointly smooth in the base, fibre and
horizontal argument. This is the regularity needed for the two real
fields in the complexified infinitesimal automorphism condition. -/
theorem Frame.relativeSmooth (a : Frame M i j s₀ F G p)
    (A : OneZeroConnection P) (hF : ContDiffAt ℝ ∞ F p)
    (hG : ContDiffAt ℝ ∞ G (F p)) (u : Coord n) :
    ContDiffAt ℝ ∞ (fun q : TotalModel n m × Coord n =>
      relativeField A i F G q.1.1 q.2 q.1.2) (p,u) := by
  have h := A.smooth i _ ((P.chart i).map_target a.target)
  rw [(P.chart i).right_inv a.target] at h
  let L : LiftMatrix n m →ₗ[ℝ] (Coord n →L[ℝ] TotalModel n m) :=
    { toFun := realBlock
      map_add' := by intros; apply ContinuousLinearMap.ext; intro; rfl
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro; rfl }
  have hl : ContDiffAt ℝ ∞ (A.toReal.lift i) (F p) :=
    L.toContinuousLinearMap.contDiff.contDiffAt.comp (F p) h
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ G) (F p) :=
    hG.fderiv_right (m := ∞) (by simp)
  have hf : ContDiffAt ℝ ∞ (fun q : TotalModel n m × Coord n => F q.1) (p,u) :=
    hF.comp (p,u) contDiff_fst.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun q : TotalModel n m × Coord n => q.2) (p,u) :=
    contDiff_snd.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun q : TotalModel n m × Coord n =>
      (fderiv ℝ G (F q.1) (A.toReal.lift i (F q.1) q.2)).2) (p,u) :=
    ((hd.comp (p,u) hf).clm_apply ((hl.comp (p,u) hf).clm_apply hu)).snd
  apply hv.congr_of_eventuallyEq
  have hc := a.chart A
  have hfst : ContinuousAt (@Prod.fst (TotalModel n m) (Coord n)) (p,u) :=
    continuousAt_fst
  filter_upwards [hfst.eventually hc.forward,hfst.eventually hc.backward]
    with q hq hq'
  rw [← hq q.2,hq'] <;> rfl

/-- The product-frame horizontal fields transform by the reference-fibre
coordinate derivative. Here B and T are the two product coordinate changes,
and L is the adapted total coordinate change. The commuting square and the
horizontal transformation law are used before taking the vertical component.
For Proposition 4.10 this permits the local readings in `radialPair` to be
compared on overlaps. The construction of the global fields and the forward
connection still require separate arguments. -/
theorem Frame.relative_change (a : Frame M i j s₀ F G p)
    (A : OneZeroConnection P)
    (B : Coord n → Coord n) (T : Coord m → Coord m)
    (L : TotalModel n m → TotalModel n m)
    (a' : Frame M i' j' s₁ F' G' (B p.1,T p.2))
    (hB : DifferentiableAt ℝ B p.1) (hT : DifferentiableAt ℝ T p.2)
    (hL : DifferentiableAt ℝ L (F p))
    (hcomm : ∀ᶠ q in 𝓝 p, F' (B q.1,T q.2) = L (F q))
    (hA : ∀ u, fderiv ℝ L (F p) (A.toReal.lift i (F p) u) =
      A.toReal.lift i' (L (F p)) (fderiv ℝ B p.1 u))
    (u : Coord n) :
    fderiv ℝ T p.2 (relativeField A i F G p.1 u p.2) =
      relativeField A i' F' G' (B p.1) (fderiv ℝ B p.1 u) (T p.2) := by
  let K : TotalModel n m → TotalModel n m := fun q => (B q.1,T q.2)
  have hb := hB.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt
  have ht := hT.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).hasFDerivAt
  have hk := hb.prodMk ht
  have hleft := (a'.smoothF.differentiableAt (by simp)).hasFDerivAt.comp p hk
  have hright := hL.hasFDerivAt.comp p
    (a.smoothF.differentiableAt (by simp)).hasFDerivAt
  have heq : F' ∘ K =ᶠ[𝓝 p] L ∘ F := hcomm
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hv := congrArg (fun D : TotalModel n m →L[ℝ] TotalModel n m =>
    D (u,relativeField A i F G p.1 u p.2)) hd
  change fderiv ℝ F' (B p.1,T p.2)
      (fderiv ℝ B p.1 u,fderiv ℝ T p.2 (Z F G (A.toReal.lift i) p.1 u p.2)) =
    fderiv ℝ L (F p) (fderiv ℝ F p (u,Z F G (A.toReal.lift i) p.1 u p.2)) at hv
  rw [(a.chart A).forward.self_of_nhds u,hA u,← hcomm.self_of_nhds,
    ← (a'.chart A).forward.self_of_nhds (fderiv ℝ B p.1 u)] at hv
  have hinv := congrArg (fderiv ℝ G' (F' (B p.1,T p.2))) hv
  rw [(a'.chart A).backward.self_of_nhds _,
    (a'.chart A).backward.self_of_nhds _] at hinv
  exact congrArg Prod.snd hinv

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {o c : S} {U : CoordinateBall n c}

private theorem baseOverlap (U : CoordinateBall n c) (a : U.coord.source)
    (k k' : S) (ha : a.val ∈ (chartAt (Coord n) k).source)
    (ha' : a.val ∈ (chartAt (Coord n) k').source) :
    let B := fun t => chartAt (Coord n) k' ((chartAt (Coord n) k).symm t)
    B (chartAt (Coord n) k a.val) = chartAt (Coord n) k' a.val ∧
    DifferentiableAt ℝ B (chartAt (Coord n) k a.val) ∧
    ∀ᶠ t in 𝓝 (chartAt (Coord n) k a.val),
      baseParam U k' (B t) = baseParam U k t := by
  classical
  intro B
  let C := chartAt (Coord n) k
  let D := chartAt (Coord n) k'
  have hc := C.symm.continuousAt (C.map_source ha)
  have hu : ∀ᶠ t in 𝓝 (C a.val), C.symm t ∈ U.coord.source := by
    apply hc.eventually
    apply U.coord.open_source.eventually_mem
    rw [C.left_inv ha]
    exact a.property
  have hd : ∀ᶠ t in 𝓝 (C a.val), C.symm t ∈ D.source := by
    apply hc.eventually
    apply D.open_source.eventually_mem
    rw [C.left_inv ha]
    exact ha'
  have h₁ := (U.compatible k a.val a.property ha).2.1
  have h₂ : ContDiffAt ℝ ∞ (fun z => D (U.coord.symm z))
      (U.coord (C.symm (C a.val))) := by
    rw [C.left_inv ha]
    exact (U.compatible k' a.val a.property ha').1.1
  have hs : ContDiffAt ℝ ∞ B (C a.val) := by
    apply (h₂.comp (C a.val) h₁).congr_of_eventuallyEq
    filter_upwards [hu] with t ht
    exact congrArg D (U.coord.left_inv ht).symm
  refine ⟨congrArg D (C.left_inv ha),hs.differentiableAt (by simp),?_⟩
  filter_upwards [hu,hd] with t ht hdt
  have he : D.symm (B t) = C.symm t := D.left_inv hdt
  have ht' : D.symm (B t) ∈ U.coord.source := by
    rw [he]
    exact ht
  apply Subtype.ext
  unfold baseParam
  rw [dite_eq_left ht',dite_eq_left ht]
  exact he

/-- Vertical coordinate change on the actual reference fibre X_o. -/
def sliceTransition (P : ComplexBundle n m Y f) (x : FiberAt f o)
    (j j' : S × Y) (v : Coord m) : Coord m :=
  (P.chart j' (slice P x j v).val).2

private theorem sliceOverlap (P : ComplexBundle n m Y f) (x : FiberAt f o)
    (j j' : S × Y) (hj : x.val ∈ (P.chart j).source)
    (hj' : x.val ∈ (P.chart j').source) :
    let R := sliceTransition P x j j'
    R (P.chart j x.val).2 = (P.chart j' x.val).2 ∧
    DifferentiableAt ℝ R (P.chart j x.val).2 ∧
    ∀ᶠ v in 𝓝 (P.chart j x.val).2, slice P x j' (R v) = slice P x j v := by
  intro R
  have hs := sliceSmooth P x j hj (P.chart j x.val).2 ((P.chart j).map_source hj)
  have h0 : (slice P x j (P.chart j x.val).2).val ∈ (P.chart j').source := by
    rw [sliceCenter P x j hj]
    exact hj'
  have hd : ContDiffAt ℝ ∞ R (P.chart j x.val).2 := (hs.2 j' h0).snd
  refine ⟨?_,hd.differentiableAt (by simp),?_⟩
  · change (P.chart j' (slice P x j (P.chart j x.val).2).val).2 = _
    rw [sliceCenter P x j hj]
  · filter_upwards [hs.1.eventually ((P.chart j').open_source.eventually_mem h0)]
      with v hv
    have hb : (P.chart j' x.val).1 = (P.chart j' (slice P x j v).val).1 := by
      rw [P.chart_eq j' _ hj',P.chart_eq j' _ hv,x.property,(slice P x j v).property]
    have hm : ((P.chart j' x.val).1,R v) ∈ (P.chart j').target := by
      rw [hb]
      exact (P.chart j').map_source hv
    have h := sliceChart P x j' hj' (R v) hm
    have he := congrArg Prod.snd h.2
    exact fiberCoord_injective P j' _ _ h.1 hv he

/-- The product and adapted chart changes commute locally. This identity
is independent of the choice or existence of a horizontal splitting. -/
private theorem familySquare
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (a : U.coord.source) (x : FiberAt f o)
    (i j i' j' : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (hi' : (e (a,x)).val ∈ (P.chart i').source)
    (hj' : x.val ∈ (P.chart j').source) :
    let p : TotalModel n m := (chartAt (Coord n) i.1 a.val,(P.chart j x.val).2)
    let p' : TotalModel n m := (chartAt (Coord n) i'.1 a.val,(P.chart j' x.val).2)
    let F := familyChart P U e i j x
    let F' := familyChart P U e i' j' x
    let B := fun t => chartAt (Coord n) i'.1 ((chartAt (Coord n) i.1).symm t)
    let R := sliceTransition P x j j'
    let L := fun z => P.chart i' ((P.chart i).symm z)
    B p.1 = p'.1 ∧ R p.2 = p'.2 ∧ F p = P.chart i (e (a,x)).val ∧
      DifferentiableAt ℝ B p.1 ∧ DifferentiableAt ℝ R p.2 ∧
      DifferentiableAt ℝ L (F p) ∧
      (∀ᶠ q in 𝓝 p, F' (B q.1,R q.2) = L (F q)) := by
  intro p p' F F' B R L
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have hq := P.inBase i _ hi
    rw [hs.1 (a,x)] at hq
    exact hq
  have ha' : a.val ∈ (chartAt (Coord n) i'.1).source := by
    have hq := P.inBase i' _ hi'
    rw [hs.1 (a,x)] at hq
    exact hq
  obtain ⟨hb0,hb,hbn⟩ := baseOverlap U a i.1 i'.1 ha ha'
  obtain ⟨hr0,hr,hrn⟩ := sliceOverlap P x j j' hj hj'
  have eb : B p.1 = p'.1 := hb0
  have er : R p.2 = p'.2 := hr0
  obtain ⟨hc,hbase⟩ := baseParam_near U i.1 a ha
  have hcenter : (baseParam U i.1 p.1,slice P x j p.2) = (a,x) :=
    Prod.ext hc (sliceCenter P x j hj)
  have h0 : F p = P.chart i (e (a,x)).val := by
    change P.chart i (e (baseParam U i.1 p.1,slice P x j p.2)).val = _
    rw [hcenter]
  have hsrc : (e (baseParam U i.1 p.1,slice P x j p.2)).val ∈ (P.chart i).source := by
    rw [hcenter]
    exact hi
  have hd : ContDiff ℝ ∞ (fun v : Coord m => ((P.chart j x.val).1,v)) :=
    contDiff_const.prodMk contDiff_id
  have hn : ∀ᶠ v in 𝓝 p.2, ((P.chart j x.val).1,v) ∈ (P.chart j).target :=
    hd.continuous.continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hj))
  have hy : ∀ᶠ v in 𝓝 p.2, (slice P x j v).val ∈ (P.chart j).source ∧
      P.chart j (slice P x j v).val = ((P.chart j x.val).1,v) :=
    hn.mono fun v hv => sliceChart P x j hj v hv
  have hf := familyForward e hs T he hu i j (P.chart j x.val).1 p
    (baseParam U i.1) (slice P x j) hbase hy hsrc
  have hfst : ContinuousAt (@Prod.fst (Coord n) (Coord m)) p := continuousAt_fst
  have hsnd : ContinuousAt (@Prod.snd (Coord n) (Coord m)) p := continuousAt_snd
  have hcomm : ∀ᶠ q in 𝓝 p, F' (B q.1,R q.2) = L (F q) := by
    filter_upwards [hf,hfst.eventually hbn,hsnd.eventually hrn] with q hq hqb hqr
    change P.chart i' (e (baseParam U i'.1 (B q.1),slice P x j' (R q.2))).val =
      P.chart i' ((P.chart i).symm
        (P.chart i (e (baseParam U i.1 q.1,slice P x j q.2)).val))
    rw [(P.chart i).left_inv hq.1]
    have eqb : baseParam U i'.1 (B q.1) = baseParam U i.1 q.1 := hqb
    have eqr : slice P x j' (R q.2) = slice P x j q.2 := hqr
    rw [eqb,eqr]
  have hL : DifferentiableAt ℝ L (F p) := by
    rw [h0]
    exact (transitionSmooth P i i' _ hi hi').differentiableAt (by simp)
  exact ⟨eb,er,h0,hb,hr,hL,hcomm⟩

/-- Li–Sheng, Proposition 4.10, converse. In a fixed smooth unitary
trivialisation the real horizontal fields in two adapted charts agree
under the actual change of reference-fibre coordinates. -/
theorem familyRelativeChange
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (A : OneZeroConnection P) (a : U.coord.source) (x : FiberAt f o)
    (i j i' j' : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (hi' : (e (a,x)).val ∈ (P.chart i').source)
    (hj' : x.val ∈ (P.chart j').source)
    (G G' : TotalModel n m → TotalModel n m) :
    let p : TotalModel n m := (chartAt (Coord n) i.1 a.val,(P.chart j x.val).2)
    let p' : TotalModel n m := (chartAt (Coord n) i'.1 a.val,(P.chart j' x.val).2)
    let F := familyChart P U e i j x
    let F' := familyChart P U e i' j' x
    Frame M i j (P.chart j x.val).1 F G p →
    Frame M i' j' (P.chart j' x.val).1 F' G' p' →
    ∀ u : Coord n,
      fderiv ℝ (sliceTransition P x j j') p.2
        (relativeField A i F G p.1 u p.2) =
      relativeField A i' F' G' p'.1
        (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) i'.1) a.val u) p'.2 := by
  intro p p' F F' h h' u
  let B := fun t => chartAt (Coord n) i'.1 ((chartAt (Coord n) i.1).symm t)
  let R := sliceTransition P x j j'
  let L := fun z => P.chart i' ((P.chart i).symm z)
  obtain ⟨eb₀,er₀,h₀,hb,hr,hL,hcomm⟩ :=
    familySquare e hs T he hu a x i j i' j' hi hj hi' hj'
  have eb : B p.1 = p'.1 := eb₀
  have er : R p.2 = p'.2 := er₀
  have h0 : F p = P.chart i (e (a,x)).val := h₀
  have hframe : Frame M i' j' (P.chart j' x.val).1 F' G' (B p.1,R p.2) := by
    rw [eb,er]
    exact h'
  have hA : ∀ b, fderiv ℝ L (F p) (A.toReal.lift i (F p) b) =
      A.toReal.lift i' (L (F p)) (fderiv ℝ B p.1 b) := by
    intro b
    have hL0 : L (P.chart i (e (a,x)).val) = P.chart i' (e (a,x)).val :=
      congrArg (P.chart i') ((P.chart i).left_inv hi)
    rw [h0,hL0]
    have hh := A.toReal.compatible i i' (e (a,x)).val hi hi' b
    rw [hs.1 (a,x)] at hh
    exact hh.symm
  have hv := h.relative_change A B R L hframe hb hr hL hcomm hA u
  rw [eb,er] at hv
  exact hv

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {o c : S} {U : CoordinateBall n c}

/-- Express a tangent vector of the ball in an adapted base chart. -/
def ballVector (U : CoordinateBall n c) (k : S) (a : U.coord.source) :
    Coord n →L[ℝ] Coord n :=
  transitionD U.coord (chartAt (Coord n) k) a.val

private theorem ballVector_change (U : CoordinateBall n c)
    (a : U.coord.source) (k k' : S)
    (ha : a.val ∈ (chartAt (Coord n) k).source)
    (ha' : a.val ∈ (chartAt (Coord n) k').source) (u : Coord n) :
    transitionD (chartAt (Coord n) k) (chartAt (Coord n) k') a.val
      (ballVector U k a u) = ballVector U k' a u := by
  let C := chartAt (Coord n) k
  let D := chartAt (Coord n) k'
  let B := fun t => C (U.coord.symm t)
  let L := fun t => D (C.symm t)
  let K := fun t => D (U.coord.symm t)
  have hb : DifferentiableAt ℝ B (U.coord a.val) :=
    (U.compatible k a.val a.property ha).1.1.differentiableAt (by simp)
  have hk : DifferentiableAt ℝ K (U.coord a.val) :=
    (U.compatible k' a.val a.property ha').1.1.differentiableAt (by simp)
  have h0 : B (U.coord a.val) = C a.val :=
    congrArg C (U.coord.left_inv a.property)
  have hl : DifferentiableAt ℝ L (B (U.coord a.val)) := by
    rw [h0]
    exact (baseOverlap U a k k' ha ha').2.1
  have hn : ∀ᶠ t in 𝓝 (U.coord a.val), U.coord.symm t ∈ C.source := by
    apply (U.coord.symm.continuousAt (U.coord.map_source a.property)).eventually
    apply C.open_source.eventually_mem
    rw [U.coord.left_inv a.property]
    exact ha
  have he : L ∘ B =ᶠ[𝓝 (U.coord a.val)] K := by
    filter_upwards [hn] with t ht
    exact congrArg D (C.left_inv ht)
  have hd := (hl.hasFDerivAt.comp (U.coord a.val) hb.hasFDerivAt).unique
    (hk.hasFDerivAt.congr_of_eventuallyEq he)
  rw [h0] at hd
  exact congrArg (fun Q : Coord n →L[ℝ] Coord n => Q u) hd

private theorem sliceTransition_self (P : ComplexBundle n m Y f)
    (x : FiberAt f o) (j : S × Y) (hj : x.val ∈ (P.chart j).source)
    (v : Coord m) :
    fderiv ℝ (sliceTransition P x j j) (P.chart j x.val).2 v = v := by
  have hd : ContDiff ℝ ∞ (fun z : Coord m => ((P.chart j x.val).1,z)) :=
    contDiff_const.prodMk contDiff_id
  have hn : ∀ᶠ z in 𝓝 (P.chart j x.val).2,
      ((P.chart j x.val).1,z) ∈ (P.chart j).target :=
    hd.continuous.continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hj))
  have he : sliceTransition P x j j =ᶠ[𝓝 (P.chart j x.val).2]
      ⇑(ContinuousLinearMap.id ℝ (Coord m)) := by
    filter_upwards [hn] with z hz
    exact congrArg Prod.snd (sliceChart P x j hj z hz).2
  rw [he.fderiv_eq,(ContinuousLinearMap.id ℝ (Coord m)).hasFDerivAt.fderiv]
  rfl

/-- Product coordinates at a point of the reference fibre. -/
def productPoint (P : ComplexBundle n m Y f) (s : S) (x : FiberAt f o)
    (i j : S × Y) : TotalModel n m :=
  (chartAt (Coord n) i.1 s,(P.chart j x.val).2)

/-- The real horizontal coefficient as a linear map on ball tangents,
computed by applying the inverse product differential to the lift. -/
def readingMap (A : OneZeroConnection P) (U : CoordinateBall n c)
    (a : U.coord.source) (i : S × Y)
    (F G : TotalModel n m → TotalModel n m) (p : TotalModel n m) :
    Coord n →L[ℝ] Coord m :=
  (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).comp
    ((fderiv ℝ G (F p)).comp ((A.toReal.lift i (F p)).comp (ballVector U i.1 a)))

private theorem readingMap_apply {i j : S × Y} {s₀ : Coord n}
    {F G : TotalModel n m → TotalModel n m} {p : TotalModel n m}
    (h : Frame M i j s₀ F G p) (A : OneZeroConnection P)
    (U : CoordinateBall n c) (a : U.coord.source) (u : Coord n) :
    readingMap A U a i F G p u =
      relativeField A i F G p.1 (ballVector U i.1 a u) p.2 := by
  have hc := h.chart A
  change (fderiv ℝ G (F p) (A.toReal.lift i (F p) (ballVector U i.1 a u))).2 = _
  rw [← hc.forward.self_of_nhds (ballVector U i.1 a u),
    hc.backward.self_of_nhds _]
  rfl

private theorem familyReadingChange
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (A : OneZeroConnection P) (a : U.coord.source) (x : FiberAt f o)
    (i j i' j' : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (hi' : (e (a,x)).val ∈ (P.chart i').source)
    (hj' : x.val ∈ (P.chart j').source)
    (G G' : TotalModel n m → TotalModel n m)
    (h : Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
      (productPoint P a.val x i j))
    (h' : Frame M i' j' (P.chart j' x.val).1 (familyChart P U e i' j' x) G'
      (productPoint P a.val x i' j')) (u : Coord n) :
    fderiv ℝ (sliceTransition P x j j') (P.chart j x.val).2
      (readingMap A U a i (familyChart P U e i j x) G
        (productPoint P a.val x i j) u) =
    readingMap A U a i' (familyChart P U e i' j' x) G'
      (productPoint P a.val x i' j') u := by
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have hq := P.inBase i _ hi
    rw [hs.1 (a,x)] at hq
    exact hq
  have ha' : a.val ∈ (chartAt (Coord n) i'.1).source := by
    have hq := P.inBase i' _ hi'
    rw [hs.1 (a,x)] at hq
    exact hq
  have hv := familyRelativeChange e hs T he hu A a x i j i' j'
    hi hj hi' hj' G G' h h' (ballVector U i.1 a u)
  rw [ballVector_change U a i.1 i'.1 ha ha' u] at hv
  rw [readingMap_apply h A U a u,readingMap_apply h' A U a u]
  exact hv

/-- A field on the reference fibre is specified in every slice chart.
Its values on a chart are required only on the chart's source. -/
def ReadsFamily (M : FiberMetric P) (A : OneZeroConnection P)
    (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m) : Prop :=
  ∀ (a : U.coord.source) (j : S × Y) (x : FiberAt f o),
    x.val ∈ (P.chart j).source →
    ∀ i, (e (a,x)).val ∈ (P.chart i).source →
    ∀ G, Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
      (productPoint P a.val x i j) →
    V a j x = readingMap A U a i (familyChart P U e i j x) G
      (productPoint P a.val x i j)

/-- Li–Sheng, Proposition 4.10, converse. Assemble the local horizontal
coefficients into real-linear fields on the whole reference fibre. The
choice of adapted total chart and local inverse disappears, and the
reference chart changes by its actual vertical derivative. Smoothness
of the assembled fields and the forward gluing remain separate steps. -/
theorem existsReferenceLift
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a)) (A : OneZeroConnection P) :
    ∃ V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m,
      ReadsFamily M A U e V ∧
      ∀ (a : U.coord.source) (x : FiberAt f o) (j j' : S × Y),
        x.val ∈ (P.chart j).source → x.val ∈ (P.chart j').source →
        ∀ u, fderiv ℝ (sliceTransition P x j j') (P.chart j x.val).2
          (V a j x u) = V a j' x u := by
  classical
  have hex (a : U.coord.source) (j : S × Y) (x : FiberAt f o) :
      ∃ D : Coord n →L[ℝ] Coord m,
        x.val ∈ (P.chart j).source →
        ∀ i, (e (a,x)).val ∈ (P.chart i).source →
        ∀ G, Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
          (productPoint P a.val x i j) →
        D = readingMap A U a i (familyChart P U e i j x) G
          (productPoint P a.val x i j) := by
    by_cases hj : x.val ∈ (P.chart j).source
    · obtain ⟨i,hi⟩ := P.covers (e (a,x)).val
      obtain ⟨_,G,h,_,_⟩ := familyFrameAt e hs T he hu a x i j hi hj
      refine ⟨readingMap A U a i (familyChart P U e i j x) G
        (productPoint P a.val x i j),?_⟩
      intro _ i' hi' G' h'
      apply ContinuousLinearMap.ext
      intro u
      have hv := familyReadingChange e hs T he hu A a x i j i' j
        hi hj hi' hj G G' h h' u
      rw [sliceTransition_self P x j hj] at hv
      exact hv
    · exact ⟨0,fun h => (hj h).elim⟩
  let V := fun a j x => (hex a j x).choose
  have hv : ReadsFamily M A U e V := fun a j x => (hex a j x).choose_spec
  refine ⟨V,hv,?_⟩
  intro a x j j' hj hj' u
  obtain ⟨i,hi⟩ := P.covers (e (a,x)).val
  obtain ⟨_,G,h,_,_⟩ := familyFrameAt e hs T he hu a x i j hi hj
  obtain ⟨_,G',h',_,_⟩ := familyFrameAt e hs T he hu a x i j' hi hj'
  rw [hv a j x hj i hi G h,hv a j' x hj' i hi G' h']
  exact familyReadingChange e hs T he hu A a x i j i j' hi hj hi hj' G G' h h' u

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {A : OneZeroConnection P} {o c : S} {U : CoordinateBall n c}
  {e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source}}
  {V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m}

/-- Changing the centre used to extend a slice does not change its germ
inside the same reference chart. -/
private theorem familyChart_germ (P : ComplexBundle n m Y f)
    (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (i j : S × Y) (x x' : FiberAt f o) (q : TotalModel n m)
    (hj : x.val ∈ (P.chart j).source) (hj' : x'.val ∈ (P.chart j).source)
    (hy : P.chart j x'.val = ((P.chart j x.val).1,q.2)) :
    familyChart P U e i j x' =ᶠ[𝓝 q] familyChart P U e i j x := by
  have hm : ((P.chart j x.val).1,q.2) ∈ (P.chart j).target := by
    rw [← hy]
    exact (P.chart j).map_source hj'
  have hd : ContDiff ℝ ∞ (fun t : TotalModel n m => ((P.chart j x.val).1,t.2)) :=
    contDiff_const.prodMk contDiff_snd
  have hn : ∀ᶠ t in 𝓝 q, ((P.chart j x.val).1,t.2) ∈ (P.chart j).target :=
    hd.continuous.continuousAt.eventually ((P.chart j).open_target.eventually_mem hm)
  filter_upwards [hn] with t ht
  have ht' : ((P.chart j x'.val).1,t.2) ∈ (P.chart j).target := by
    rw [hy]
    exact ht
  have h₁ := sliceChart P x' j hj' t.2 ht'
  have h₂ := sliceChart P x j hj t.2 ht
  have he : slice P x' j t.2 = slice P x j t.2 := by
    apply fiberCoord_injective P j _ _ h₁.1 h₂.1
    rw [h₁.2,h₂.2]
  unfold familyChart
  rw [he]

/-- Near a point, the assembled reference field is computed by a single
moving inverse chart. The forward differential determines the field uniquely,
so the inverse chosen at each nearby point need not vary smoothly. -/
theorem ReadsFamily.localFormula (hV : ReadsFamily M A U e V)
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (G : TotalModel n m → TotalModel n m)
    (h : Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
      (productPoint P a.val x i j)) :
    ∀ᶠ q in 𝓝 (productPoint P a.val x i j), ∀ u : Coord n,
      V (baseParam U i.1 q.1) j (slice P x j q.2) u =
        relativeField A i (familyChart P U e i j x) G q.1
          (ballVector U i.1 (baseParam U i.1 q.1) u) q.2 := by
  let p := productPoint P a.val x i j
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have ht := P.inBase i _ hi
    rw [hs.1 (a,x)] at ht
    exact ht
  obtain ⟨hb0,hb⟩ := baseParam_near U i.1 a ha
  have hcenter : (baseParam U i.1 p.1,slice P x j p.2) = (a,x) :=
    Prod.ext hb0 (sliceCenter P x j hj)
  have hi₀ : (e (baseParam U i.1 p.1,slice P x j p.2)).val ∈
      (P.chart i).source := by
    rw [hcenter]
    exact hi
  have hd : ContDiff ℝ ∞ (fun v : Coord m => ((P.chart j x.val).1,v)) :=
    contDiff_const.prodMk contDiff_id
  have hn : ∀ᶠ v in 𝓝 p.2, ((P.chart j x.val).1,v) ∈ (P.chart j).target :=
    hd.continuous.continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hj))
  have hy : ∀ᶠ v in 𝓝 p.2, (slice P x j v).val ∈ (P.chart j).source ∧
      P.chart j (slice P x j v).val = ((P.chart j x.val).1,v) :=
    hn.mono fun v hv => sliceChart P x j hj v hv
  have hf := familyForward e hs T he hu i j (P.chart j x.val).1 p
    (baseParam U i.1) (slice P x j) hb hy hi₀
  have hfst : ContinuousAt (@Prod.fst (Coord n) (Coord m)) p := continuousAt_fst
  have hsnd : ContinuousAt (@Prod.snd (Coord n) (Coord m)) p := continuousAt_snd
  have hc := h.chart A
  filter_upwards [hf,hfst.eventually hb,hsnd.eventually hy,hc.forward,hc.backward]
    with q hq hqb hqy hforward hback
  intro u
  let a' := baseParam U i.1 q.1
  let x' := slice P x j q.2
  have hi' : (e (a',x')).val ∈ (P.chart i).source := hq.1
  have hj' : x'.val ∈ (P.chart j).source := hqy.1
  have hp : productPoint P a'.val x' i j = q := by
    have hsecond := congrArg Prod.snd hqy.2
    exact Prod.ext hqb.2 hsecond
  obtain ⟨_,G',hk₀,_,_⟩ := familyFrameAt e hs T he hu a' x' i j hi' hj'
  have hk : Frame M i j (P.chart j x'.val).1 (familyChart P U e i j x') G'
      (productPoint P a'.val x' i j) := hk₀
  have hr := hV a' j x' hj' i hi' G' hk
  rw [hp] at hk hr
  change V a' j x' u = _
  rw [hr,readingMap_apply hk A U a' u]
  have hg := familyChart_germ P U e i j x x' q hj hj' hqy.2
  let w := ballVector U i.1 a' u
  have hw := (hk.chart A).forward.self_of_nhds w
  rw [hg.fderiv_eq,hg.self_of_nhds,← hforward w] at hw
  have hinv := congrArg (fderiv ℝ G (familyChart P U e i j x q)) hw
  rw [hback _,hback _] at hinv
  have hsecond := congrArg Prod.snd hinv
  exact hsecond

/-- Li–Sheng, Proposition 4.10, converse. In every slice of the reference
fibre, the assembled horizontal field annihilates the Kähler form and its
associated metric. The germ identity is needed here because the preservation
test differentiates the field in the fibre variable. Joint regularity and the
forward construction of an associated connection remain separate. -/
theorem ReadsFamily.kills (hV : ReadsFamily M A U e V)
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a)) (hA : AssociatedKahler M d A)
    (a : U.coord.source) (j : S × Y) (x : FiberAt f o)
    (hj : x.val ∈ (P.chart j).source) (u : Coord n) :
    let W := fun v => V a j (slice P x j v) u
    ContDiffAt ℝ ∞ W (P.chart j x.val).2 ∧
      KillsAt (sliceReading M j (P.chart j x.val).1) W (P.chart j x.val).2 := by
  intro W
  obtain ⟨i,hi⟩ := P.covers (e (a,x)).val
  obtain ⟨_,G,h,hF,hG⟩ := familyFrameAt e hs T he hu a x i j hi hj
  let p := productPoint P a.val x i j
  let F := familyChart P U e i j x
  let w := ballVector U i.1 a u
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have ht := P.inBase i _ hi
    rw [hs.1 (a,x)] at ht
    exact ht
  have hb : baseParam U i.1 p.1 = a := (baseParam_near U i.1 a ha).1
  have hl := hV.localFormula hs T he hu a x i j hi hj G h
  have hd : ContDiff ℝ ∞ (fun v : Coord m => (p.1,v)) :=
    contDiff_const.prodMk contDiff_id
  have hg : W =ᶠ[𝓝 p.2] relativeField A i F G p.1 w := by
    have hc : ContinuousAt (fun v : Coord m => (p.1,v)) p.2 :=
      hd.continuous.continuousAt
    filter_upwards [hc.eventually hl] with v hv
    have ht := hv u
    change V (baseParam U i.1 p.1) j (slice P x j v) u =
      relativeField A i F G p.1 (ballVector U i.1 (baseParam U i.1 p.1) u) v at ht
    rw [hb] at ht
    exact ht
  have hreg : ContDiffAt ℝ ∞ (relativeField A i F G p.1 w) p.2 := by
    have hd' : ContDiff ℝ ∞ (fun v : Coord m => ((p.1,v),w)) :=
      hd.prodMk contDiff_const
    have hinner : ContDiffAt ℝ ∞ (fun v : Coord m => ((p.1,v),w)) p.2 :=
      hd'.contDiffAt
    have hcomp := (h.relativeSmooth A hF hG w).comp p.2 hinner
    exact hcomp
  have hk := ((h.criterion d A).mp
    ((equations_iff M d A).mp hA i _ h.target)).2 w
  refine ⟨hreg.congr_of_eventuallyEq hg,?_⟩
  intro v v'
  change fderiv ℝ (sliceReading M j (P.chart j x.val).1) (p.2,v,v')
    (W p.2,fderiv ℝ W p.2 v,fderiv ℝ W p.2 v') = 0
  rw [hg.self_of_nhds,hg.fderiv_eq]
  exact hk v v'

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {A : OneZeroConnection P} {o c : S} {U : CoordinateBall n c}
  {e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source}}
  {V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m}

/-- The tangent coordinate change from a holomorphic ball commutes with I. -/
private theorem ballVector_I (U : CoordinateBall n c) (k : S)
    (a : U.coord.source) (ha : a.val ∈ (chartAt (Coord n) k).source)
    (u : Coord n) :
    ballVector U k a (Complex.I • u) = Complex.I • ballVector U k a u := by
  let B := fun t => chartAt (Coord n) k (U.coord.symm t)
  have h : DifferentiableAt ℂ B (U.coord a.val) :=
    (U.compatible k a.val a.property ha).1.2
  have hd := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  change fderiv ℝ B (U.coord a.val) (Complex.I • u) =
    Complex.I • fderiv ℝ B (U.coord a.val) u
  rw [hd]
  exact map_smul (fderiv ℂ B (U.coord a.val)) Complex.I u

/-- Joint smoothness in the ball, the reference fibre and the tangent
argument, tested on smooth plots as in SmoothBundleEquiv. -/
def SmoothReferenceLift (P : ComplexBundle n m Y f) (U : CoordinateBall n c)
    (V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m) : Prop :=
  ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q],
    ∀ (s : Q → U.coord.source) (x : Q → FiberAt f o) (u : Q → Coord n)
      (z : Q) (j : S × Y),
    ContDiffAt ℝ ∞ (fun t => U.coord (s t).val) z →
    Plot P (fun t => (x t).val) z → ContDiffAt ℝ ∞ u z →
    (x z).val ∈ (P.chart j).source →
    ContDiffAt ℝ ∞ (fun t => V (s t) j (x t) (u t)) z

theorem ReadsFamily.smooth (hV : ReadsFamily M A U e V)
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a)) : SmoothReferenceLift P U V := by
  intro Q _ _ s x u z j hb hx hu' hj
  obtain ⟨i,hi⟩ := P.covers (e (s z,x z)).val
  obtain ⟨_,G,h,hF,hG⟩ := familyFrameAt e hs T he hu (s z) (x z) i j hi hj
  have ha : (s z).val ∈ (chartAt (Coord n) i.1).source := by
    have ht := P.inBase i _ hi
    rw [hs.1 (s z,x z)] at ht
    exact ht
  let C := chartAt (Coord n) i.1
  let B := fun r => C (U.coord.symm r)
  let q : Q → TotalModel n m := fun t => (C (s t).val,(P.chart j (x t).val).2)
  let w : Q → Coord n := fun t => ballVector U i.1 (s t) (u t)
  let F := familyChart P U e i j (x z)
  have hB : ContDiffAt ℝ ∞ B (U.coord (s z).val) :=
    (U.compatible i.1 (s z).val (s z).property ha).1.1
  have hc : ContDiffAt ℝ ∞ (fun t => C (s t).val) z := by
    apply (hB.comp z hb).congr_of_eventuallyEq
    exact Eventually.of_forall fun t =>
      congrArg C (U.coord.left_inv (s t).property).symm
  have hq : ContDiffAt ℝ ∞ q z := hc.prodMk (hx.2 j hj).snd
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ B) (U.coord (s z).val) :=
    hB.fderiv_right (m := ∞) (by simp)
  have hw : ContDiffAt ℝ ∞ w z := (hD.comp z hb).clm_apply hu'
  have hinner : ContDiffAt ℝ ∞ (fun t => (q t,w t)) z := hq.prodMk hw
  have hreg := (h.relativeSmooth A hF hG (w z)).comp z hinner
  have hl := hV.localFormula hs T he hu (s z) (x z) i j hi hj G h
  have hn := (hs.2.1 Q s x z hb hx).1.eventually
    ((P.chart i).open_source.eventually_mem hi)
  apply hreg.congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.eventually hl,hn,
    hx.1.eventually ((P.chart j).open_source.eventually_mem hj)] with t ht hit hjt
  have hat := P.inBase i _ hit
  rw [hs.1 (s t,x t)] at hat
  have hbase : baseParam U i.1 (q t).1 = s t :=
    (baseParam_near U i.1 (s t) hat).1
  have hfirst : (P.chart j (x z).val).1 = (P.chart j (x t).val).1 := by
    rw [P.chart_eq j _ hj,P.chart_eq j _ hjt,(x z).property,(x t).property]
  have hm : ((P.chart j (x z).val).1,(q t).2) ∈ (P.chart j).target := by
    rw [hfirst]
    exact (P.chart j).map_source hjt
  have hy := sliceChart P (x z) j hj (q t).2 hm
  have hy₂ := congrArg Prod.snd hy.2
  have hslice : slice P (x z) j (q t).2 = x t :=
    fiberCoord_injective P j _ _ hy.1 hjt hy₂
  have hv : V (baseParam U i.1 (q t).1) j (slice P (x z) j (q t).2) (u t) =
      relativeField A i F G (q t).1
        (ballVector U i.1 (baseParam U i.1 (q t).1) (u t)) (q t).2 := ht (u t)
  rw [hbase,hslice] at hv
  exact hv

/-- A smooth vector field on the entire reference fibre, with the actual
slice transition law, preserving both the form and its associated metric. -/
def InfinitesimalUnitary (M : FiberMetric P)
    (W : S × Y → FiberAt f o → Coord m) : Prop :=
  ∀ (j : S × Y) (x : FiberAt f o), x.val ∈ (P.chart j).source →
    (∀ j', x.val ∈ (P.chart j').source →
      fderiv ℝ (sliceTransition P x j j') (P.chart j x.val).2 (W j x) = W j' x) ∧
    ContDiffAt ℝ ∞ (fun v => W j (slice P x j v)) (P.chart j x.val).2 ∧
    KillsAt (sliceReading M j (P.chart j x.val).1)
      (fun v => W j (slice P x j v)) (P.chart j x.val).2

/-- Li–Sheng, Proposition 4.10, converse. In every smooth unitary
trivialisation, the two witnesses for the complexified Dolbeault difference
are the real horizontal fields evaluated at u/2 and Iu/2. They are smooth
jointly and satisfy the infinitesimal unitary equations on the entire
reference fibre. No uniqueness of the decomposition is used. Constructing
the covering atlas and the forward implication remain separate. -/
theorem unitaryFamilyDecomposition
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a)) (hA : AssociatedKahler M d A) :
    ∃ V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m,
      SmoothReferenceLift P U V ∧
      (∀ (a : U.coord.source) (u : Coord n),
        InfinitesimalUnitary M (fun j x => V a j x u)) ∧
      ∀ (a : U.coord.source) (u : Coord n) (x : FiberAt f o) (i j : S × Y),
        (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
        ∀ G, Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
          (productPoint P a.val x i j) →
        coefficient P d i (familyChart P U e i j x) G (productPoint P a.val x i j)
          (ballVector U i.1 a u) =
          V a j x ((2 : ℝ)⁻¹ • u) +
            P.J j (P.chart j x.val) (V a j x ((2 : ℝ)⁻¹ • (Complex.I • u))) := by
  obtain ⟨V,hV,hchange⟩ := existsReferenceLift e hs T he hu A
  refine ⟨V,hV.smooth hs T he hu,?_,?_⟩
  · intro a u j x hj
    exact ⟨fun j' hj' => hchange a x j j' hj hj' u,
      hV.kills hs T he hu hA a j x hj u⟩
  · intro a u x i j hi hj G h
    have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
      have ht := P.inBase i _ hi
      rw [hs.1 (a,x)] at ht
      exact ht
    let p := productPoint P a.val x i j
    let F := familyChart P U e i j x
    have hv (b : Coord n) : V a j x b =
        relativeField A i F G p.1 (ballVector U i.1 a b) p.2 := by
      rw [hV a j x hj i hi G h]
      exact readingMap_apply h A U a b
    have hcoeff := (coefficientPair h hA (ballVector U i.1 a u)).2.2.2.2
    rw [map_smul (V a j x) (2 : ℝ)⁻¹ u,
      map_smul (V a j x) (2 : ℝ)⁻¹ (Complex.I • u),
      map_smul (P.J j (P.chart j x.val)) (2 : ℝ)⁻¹,
      ← smul_add,hv u,hv (Complex.I • u),ballVector_I U i.1 a ha u]
    exact hcoeff

private theorem baseChartRegular (a b : S) (w : Coord n)
    (hw : w ∈ (chartAt (Coord n) a).target)
    (hb : (chartAt (Coord n) a).symm w ∈ (chartAt (Coord n) b).source) :
    ContDiffAt ℝ ∞ (fun z => chartAt (Coord n) b ((chartAt (Coord n) a).symm z)) w ∧
    DifferentiableAt ℂ (fun z => chartAt (Coord n) b ((chartAt (Coord n) a).symm z)) w := by
  constructor
  · letI : IsManifold 𝓘(ℝ,Coord n) ∞ S :=
      NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold
        (E := Coord n) (X := S)
    have hi : ContMDiffOn 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞
        (chartAt (Coord n) a).symm (chartAt (Coord n) a).target :=
      contMDiffOn_chart_symm
    have ho : ContMDiffOn 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞
        (chartAt (Coord n) b) (chartAt (Coord n) b).source :=
      contMDiffOn_chart
    have h := (ho.contMDiffAt ((chartAt (Coord n) b).open_source.mem_nhds hb)).comp w
      (hi.contMDiffAt ((chartAt (Coord n) a).open_target.mem_nhds hw))
    exact contMDiffAt_iff_contDiffAt.mp h
  · have hi := (mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) a).mdifferentiableAt_symm hw
    have ho := (mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) b).mdifferentiableAt hb
    exact mdifferentiableAt_iff_differentiableAt.mp (ho.comp w hi)

/-- Restrict a manifold chart to a Euclidean ball around its centre.
Both transition directions retain their real and complex regularity. -/
theorem coordinateBallAt (c : S) : Nonempty (CoordinateBall n c) := by
  let C := chartAt (Coord n) c
  have hc : c ∈ C.source := mem_chart_source _ _
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (C.open_target.mem_nhds (C.map_source hc))
  let W := Metric.ball (C c) r
  have hW : IsOpen W := Metric.isOpen_ball
  have hsrc : IsOpen (C.source ∩ C ⁻¹' W) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (C.open_source.mem_nhds hx.1)
      ((C.continuousAt hx.1).preimage_mem_nhds (hW.mem_nhds hx.2))
  let D : OpenPartialHomeomorph S (Coord n) :=
    { toFun := C
      invFun := C.symm
      source := C.source ∩ C ⁻¹' W
      target := W
      map_source' := fun _ hx => hx.2
      map_target' := by
        intro z hz
        refine ⟨C.map_target (hsub hz),?_⟩
        change C (C.symm z) ∈ W
        rw [C.right_inv (hsub hz)]
        exact hz
      left_inv' := fun _ hx => C.left_inv hx.1
      right_inv' := fun _ hz => C.right_inv (hsub hz)
      open_source := hsrc
      open_target := hW
      continuousOn_toFun := C.continuousOn.mono inter_subset_left
      continuousOn_invFun := C.symm.continuousOn.mono hsub }
  have hcenter : C c ∈ Metric.ball (C c) r := Metric.mem_ball_self hr
  refine ⟨⟨D,⟨hc,hcenter⟩,convex_ball (C c) r,?_⟩⟩
  intro i x hx hi
  have hxc : x ∈ C.source := hx.1
  have h₁ : C.symm (C x) ∈ (chartAt (Coord n) i).source := by
    rw [C.left_inv hxc]
    exact hi
  have h₂ : (chartAt (Coord n) i).symm (chartAt (Coord n) i x) ∈ C.source := by
    rw [(chartAt (Coord n) i).left_inv hi]
    exact hxc
  exact ⟨baseChartRegular c i (C x) (C.map_source hxc) h₁,
    baseChartRegular i c (chartAt (Coord n) i x)
      ((chartAt (Coord n) i).map_source hi) h₂⟩

/-- Li–Sheng, Proposition 4.10, converse. Connectedness supplies a route
from one fixed reference fibre to each ball centre. Complete transport
then gives a covering unitary atlas and jointly smooth infinitesimal
unitary fields witnessing the complexified Dolbeault difference.
The forward construction of a global connection remains separate. -/
theorem completeUnitaryAtlas [ConnectedSpace S]
    (hA : AssociatedKahler M d A) (H : CompleteConnection A) (o : S) :
    ∃ balls : ∀ c : S, CoordinateBall n c,
      (∀ s : S, ∃ c : S, s ∈ (balls c).coord.source) ∧
      ∀ c : S, ∃ E : (balls c).coord.source × FiberAt f o ≃
          {x : X // f x ∈ (balls c).coord.source},
        SmoothBundleEquiv P (balls c) E ∧
        (∃ T : ∀ a : (balls c).coord.source, FiberAt f o ≃ FiberAt f a.val,
          (∀ a x, (E (a,x)).val = (T a x).val) ∧
          ∀ a, IsUnitary M (T a)) ∧
        ∃ V : (balls c).coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m,
          SmoothReferenceLift P (balls c) V ∧
          (∀ (a : (balls c).coord.source) (u : Coord n),
            InfinitesimalUnitary M (fun j x => V a j x u)) ∧
          ∀ (a : (balls c).coord.source) (u : Coord n) (x : FiberAt f o) (i j : S × Y),
            (E (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
            ∀ G, Frame M i j (P.chart j x.val).1 (familyChart P (balls c) E i j x) G
              (productPoint P a.val x i j) →
            coefficient P d i (familyChart P (balls c) E i j x) G
              (productPoint P a.val x i j) (ballVector (balls c) i.1 a u) =
              V a j x ((2 : ℝ)⁻¹ • u) +
                P.J j (P.chart j x.val) (V a j x ((2 : ℝ)⁻¹ • (Complex.I • u))) := by
  classical
  let balls : ∀ c : S, CoordinateBall n c :=
    fun c => Classical.choice (coordinateBallAt (n := n) c)
  refine ⟨balls,fun s => ⟨s,(balls s).center⟩,?_⟩
  intro c
  obtain ⟨σ⟩ := routesFromReference o balls c
  obtain ⟨E,hs,he,_,hu⟩ := smoothUnitaryRadialTransport hA H σ (balls c)
  let T : ∀ a : (balls c).coord.source, FiberAt f o ≃ FiberAt f a.val :=
    fun a => (walk H σ).trans (parallel H ((balls c).radial a))
  refine ⟨E,hs,⟨T,he,hu⟩,?_⟩
  exact unitaryFamilyDecomposition (M := M) (d := d) (A := A)
    E hs (fun a => ⇑(T a)) he hu hA

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NonlinearHodge.PaperGeometry.MovingVertical
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {i j : S × Y} {s₀ : Coord n}
  {F G : TotalModel n m → TotalModel n m} {p : TotalModel n m}
  {H : TotalModel n m → Coord n →L[ℝ] TotalModel n m}
  {W : TotalModel n m → Coord n → Coord m}

/-- The vertical differential of a moving product chart is a right inverse
of the inverse chart's vertical differential in the opposite composition.
This uses only the frame, before any global connection is constructed. -/
theorem Frame.verticalRightInverse (a : Frame M i j s₀ F G p)
    (v : Coord m) : vmap F p (vmap G (F p) v) = v := by
  let π := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  let L := ContinuousLinearMap.id ℝ (TotalModel n m)
  have hg : DifferentiableAt ℝ G (F p) := a.smoothG.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ F (G (F p)) := by
    rw [a.gf.self_of_nhds]
    exact a.smoothF.differentiableAt (by simp)
  have he : F ∘ G =ᶠ[𝓝 (F p)] ⇑L := a.fg
  have hd := (hf.hasFDerivAt.comp (F p) hg.hasFDerivAt).unique
    (L.hasFDerivAt.congr_of_eventuallyEq he)
  rw [a.gf.self_of_nhds] at hd
  have ho : ⇑π ∘ G =ᶠ[𝓝 (F p)] ⇑π := a.over
  have hπ := (π.hasFDerivAt.comp (F p) hg.hasFDerivAt).unique
    (π.hasFDerivAt.congr_of_eventuallyEq ho)
  have hv := congrArg (fun D : TotalModel n m →L[ℝ] Coord n => D (0,v)) hπ
  have hvert : fderiv ℝ G (F p) (0,v) = (0,vmap G (F p) v) :=
    Prod.ext hv rfl
  have h := congrArg (fun D : TotalModel n m →L[ℝ] TotalModel n m => D (0,v)) hd
  change fderiv ℝ F p (fderiv ℝ G (F p) (0,v)) = (0,v) at h
  rw [hvert] at h
  have h₂ := congrArg Prod.snd h
  exact h₂

/-- Pushing a product horizontal field through a moving chart gives a
splitting. Its projection follows by differentiating the local inverse. -/
private theorem Frame.pushChart (a : Frame M i j s₀ F G p)
    (hH : DifferentiableAt ℝ H (F p))
    (hpush : ∀ᶠ q in 𝓝 p, ∀ b, H (F q) b = fderiv ℝ F q (b,W q b)) :
    ChartAt F G H p := by
  refine ⟨a.smoothF,a.smoothG,hH,a.gf,a.fg,?_⟩
  let π := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  have he : proj G ∘ F =ᶠ[𝓝 p] ⇑π := by
    filter_upwards [a.gf] with q hq
    exact congrArg Prod.fst hq
  have hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 F q := by
    have h₁ : ContDiffAt ℝ 1 F p := a.smoothF.of_le (by norm_num)
    exact h₁.eventually (by norm_num)
  have hg₀ : ContDiffAt ℝ 2 (proj G) (F p) := a.smoothG.fst
  have hg : ∀ᶠ z in 𝓝 (F p), ContDiffAt ℝ 1 (proj G) z := by
    have h₁ : ContDiffAt ℝ 1 (proj G) (F p) := hg₀.of_le (by norm_num)
    exact h₁.eventually (by norm_num)
  have hn : ∀ᶠ q in 𝓝 p, ∀ b, fderiv ℝ (proj G) (F q) (H (F q) b) = b := by
    filter_upwards [hf,a.smoothF.continuousAt.eventually hg,hpush,
      eventually_eventually_nhds.mpr he] with q hq hq' hp heq
    intro b
    have heq' : proj G ∘ F =ᶠ[𝓝 q] ⇑π := heq
    have hd := (hq'.differentiableAt_one.hasFDerivAt.comp q
      hq.differentiableAt_one.hasFDerivAt).unique
        (π.hasFDerivAt.congr_of_eventuallyEq heq')
    rw [hp b]
    exact congrArg (fun D : TotalModel n m →L[ℝ] Coord n => D (b,W q b)) hd
  have ht := a.smoothG.continuousAt.tendsto
  rw [a.gf.self_of_nhds] at ht
  filter_upwards [a.fg,ht.eventually hn] with z hz h
  rw [hz] at h
  exact h

/-- Li–Sheng, Proposition 4.10, forward direction, equation
`eq:kah_al_conn_loc`. A real horizontal field pushed from the unitary
product has the prescribed Dolbeault coefficient and preserves both
vertical tensors whenever its anti-linear projection is the pulled-back
Dolbeault difference and its fibre fields are infinitesimally unitary.
The construction of smooth reference fields from the complex span and
assembly of the local lift matrices remain separate. -/
theorem Frame.pushEquations (a : Frame M i j s₀ F G p)
    (d : DbarCoefficients n m S Y)
    (hH : DifferentiableAt ℝ H (F p))
    (hpush : ∀ᶠ q in 𝓝 p, ∀ b, H (F q) b = fderiv ℝ F q (b,W q b))
    (hcoeff : ∀ b, coefficient P d i F G p b =
      anti (P.J j (s₀,p.2)) (W p) b)
    (hkill : ∀ b, KillsAt (sliceReading M j s₀) (fun y => W (p.1,y) b) p.2) :
    (∀ b, d i (F p) b = (2 : ℝ)⁻¹ •
      ((H (F p) b).2 + P.J i (F p) (H (F p) (Complex.I • b)).2)) ∧
    (∀ b : Coord n, ∀ v w : Coord m,
      let V := fun z => H z b
      fderiv ℝ (tensor M i) (F p,(0,v),(0,w))
        (V (F p),fderiv ℝ V (F p) (0,v),fderiv ℝ V (F p) (0,w)) = 0) := by
  have c := a.pushChart hH hpush
  have hz : ∀ᶠ q in 𝓝 p, ∀ b, Z F G H q.1 b q.2 = W q b := by
    filter_upwards [hpush,c.forward,c.backward] with q hp hf hb
    intro b
    have he := (hp b).symm.trans (hf b).symm
    have hd := congrArg (fderiv ℝ G (F q)) he
    rw [hb _,hb _] at hd
    have h₂ := congrArg Prod.snd hd
    exact h₂.symm
  have hz₀ : (fun b => Z F G H p.1 b p.2) = W p :=
    funext fun b => hz.self_of_nhds b
  constructor
  · intro b
    have ha := anti_change c (P.J i (F p)) (P.J j (s₀,p.2))
      a.unitary.self_of_nhds.1 b
    have hc := congrArg (vmap F p) (hcoeff b)
    unfold coefficient at hc
    rw [a.verticalRightInverse] at hc
    change d i (F p) b = anti (P.J i (F p)) (fun u => (H (F p) u).2) b
    rw [ha,hz₀,← hc,add_comm,sub_add_cancel]
  · apply (preserves_iff c a.over M i a.target _ a.pull a.sliceDiff).mpr
    intro b
    have ht : ContinuousAt (fun y : Coord m => (p.1,y)) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    have he : Z F G H p.1 b =ᶠ[𝓝 p.2] (fun y => W (p.1,y) b) := by
      filter_upwards [ht.eventually hz] with y hy
      exact hy b
    intro v w
    rw [he.self_of_nhds,he.fderiv_eq]
    exact hkill b v w

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {o c : S} {U : CoordinateBall n c}
  {V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m}

private theorem chartReturn (C D : OpenPartialHomeomorph S (Coord n))
    (s : S) (hc : s ∈ C.source) (hd : s ∈ D.source)
    (h₁ : ContDiffAt ℝ ∞ (fun t => D (C.symm t)) (C s))
    (h₂ : ContDiffAt ℝ ∞ (fun t => C (D.symm t)) (D s)) (b : Coord n) :
    transitionD D C s (transitionD C D s b) = b := by
  let L := fun t => D (C.symm t)
  let R := fun t => C (D.symm t)
  have h0 : L (C s) = D s := congrArg D (C.left_inv hc)
  have hl : DifferentiableAt ℝ L (C s) := h₁.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ R (L (C s)) := by
    rw [h0]
    exact h₂.differentiableAt (by simp)
  have hn : ∀ᶠ t in 𝓝 (C s), C.symm t ∈ D.source := by
    apply (C.symm.continuousAt (C.map_source hc)).eventually
    apply D.open_source.eventually_mem
    rw [C.left_inv hc]
    exact hd
  have he : R ∘ L =ᶠ[𝓝 (C s)] ⇑(ContinuousLinearMap.id ℝ (Coord n)) := by
    filter_upwards [hn,C.open_target.eventually_mem (C.map_source hc)] with t ht ht'
    change C (D.symm (D (C.symm t))) = t
    rw [D.left_inv ht,C.right_inv ht']
  have h := (hr.hasFDerivAt.comp (C s) hl.hasFDerivAt).unique
    ((ContinuousLinearMap.id ℝ (Coord n)).hasFDerivAt.congr_of_eventuallyEq he)
  rw [h0] at h
  exact congrArg (fun K : Coord n →L[ℝ] Coord n => K b) h

/-- Tangent coordinates in the ball, starting in an adapted base chart. -/
def toBall (U : CoordinateBall n c) (k : S) (t : Coord n) :
    Coord n →L[ℝ] Coord n :=
  fderiv ℝ (fun r => U.coord ((chartAt (Coord n) k).symm r)) t

private theorem ballVector_toBall (U : CoordinateBall n c) (k : S)
    (a : U.coord.source) (ha : a.val ∈ (chartAt (Coord n) k).source)
    (b : Coord n) :
    ballVector U k a (toBall U k (chartAt (Coord n) k a.val) b) = b := by
  have h := U.compatible k a.val a.property ha
  exact chartReturn (chartAt (Coord n) k) U.coord a.val ha a.property h.2.1 h.1.1 b

private theorem toBall_ballVector (U : CoordinateBall n c) (k : S)
    (a : U.coord.source) (ha : a.val ∈ (chartAt (Coord n) k).source)
    (b : Coord n) :
    toBall U k (chartAt (Coord n) k a.val) (ballVector U k a b) = b := by
  have h := U.compatible k a.val a.property ha
  exact chartReturn U.coord (chartAt (Coord n) k) a.val a.property ha h.1.1 h.2.1 b

/-- Real vertical velocity of the product lift in adapted base coordinates.
The reference field is evaluated on the actual slice of the fixed fibre. -/
def referenceVelocity (P : ComplexBundle n m Y f) (U : CoordinateBall n c)
    (V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m)
    (i j : S × Y) (x : FiberAt f o) (q : TotalModel n m) :
    Coord n →L[ℝ] Coord m :=
  (V (baseParam U i.1 q.1) j (slice P x j q.2)).comp (toBall U i.1 q.1)

private theorem referenceVelocitySmooth (hV : SmoothReferenceLift P U V)
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y)
    (ha : a.val ∈ (chartAt (Coord n) i.1).source)
    (hj : x.val ∈ (P.chart j).source) (b : Coord n) :
    ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n =>
      referenceVelocity P U V i j x r.1 r.2) (productPoint P a.val x i j,b) := by
  let p := productPoint P a.val x i j
  let z := (p,b)
  let C := chartAt (Coord n) i.1
  let B := fun t => U.coord (C.symm t)
  have hB : ContDiffAt ℝ ∞ B p.1 :=
    (U.compatible i.1 a.val a.property ha).2.1
  have hbase : ContDiffAt ℝ ∞ (fun t => U.coord (baseParam U i.1 t).val) p.1 := by
    apply hB.congr_of_eventuallyEq
    filter_upwards [(baseParam_near U i.1 a ha).2] with t ht
    have he := C.left_inv ht.1
    have ht' : C (baseParam U i.1 t).val = t := ht.2
    rw [ht'] at he
    exact congrArg U.coord he.symm
  have hq : ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n => r.1) z :=
    contDiff_fst.contDiffAt
  have hb : ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n => r.2) z :=
    contDiff_snd.contDiffAt
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ B) p.1 := hB.fderiv_right (m := ∞) (by simp)
  have hw : ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n =>
      toBall U i.1 r.1.1 r.2) z :=
    (hD.comp z hq.fst).clm_apply hb
  have hs := sliceSmooth P x j hj (P.chart j x.val).2 ((P.chart j).map_source hj)
  have hx : Plot P (fun r : TotalModel n m × Coord n => (slice P x j r.1.2).val) z := by
    have hcont := hs.1.tendsto.comp hq.snd.continuousAt.tendsto
    refine ⟨hcont,?_⟩
    intro k hk
    have hchart := (hs.2 k hk).comp z hq.snd
    exact hchart
  have hj' : (slice P x j p.2).val ∈ (P.chart j).source := by
    have h0 : slice P x j p.2 = x := sliceCenter P x j hj
    rw [h0]
    exact hj
  have hbase' := hbase.comp z hq.fst
  exact hV (TotalModel n m × Coord n)
    (fun r => baseParam U i.1 r.1.1) (fun r => slice P x j r.1.2)
    (fun r => toBall U i.1 r.1.1 r.2) z j hbase' hx hw hj'

/-- Recover smoothness of a family of linear maps by differentiating
its joint evaluation in the linear variable at zero. -/
private theorem smoothLinearFamily {D E T : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {K : D → E →L[ℝ] T} {z : D}
    (h : ContDiffAt ℝ ∞ (fun r : D × E => K r.1 r.2) (z,0)) :
    ContDiffAt ℝ ∞ K z := by
  let F : D × E → T := fun r => K r.1 r.2
  let L := ContinuousLinearMap.inr ℝ D E
  have hi : ContDiffAt ℝ ∞ (fun t : D => (t,(0 : E))) z :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) (z,0) :=
    h.fderiv_right (m := ∞) (by simp)
  have hc : ContDiffAt ℝ ∞ (fun t : D => (fderiv ℝ F (t,0)).comp L) z :=
    (hd.comp z hi).clm_comp contDiffAt_const
  have h₁ : ContDiffAt ℝ 1 F (z,0) := h.of_le (by simp)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.eventually (h₁.eventually (by norm_num))] with t ht
  have hin : HasFDerivAt (fun v : E => ((0 : D),v)) L (0 : E) := L.hasFDerivAt
  have he : HasFDerivAt (fun v : E => (t,v)) L (0 : E) := by
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using hin.const_add (t,(0 : E))
  exact (K t).hasFDerivAt.unique (ht.differentiableAt_one.hasFDerivAt.comp (0 : E) he)

/-- Push the product splitting through the forward chart differential. -/
def pushLift (F G : TotalModel n m → TotalModel n m)
    (W : TotalModel n m → Coord n →L[ℝ] Coord m) (z : TotalModel n m) :
    Coord n →L[ℝ] TotalModel n m :=
  (fderiv ℝ F (G z)).comp ((ContinuousLinearMap.id ℝ (Coord n)).prod (W (G z)))

/-- Li–Sheng, Proposition 4.10, forward direction, equation
`eq:kah_al_conn_loc`. Construct the local real splitting from smooth
infinitesimal unitary fields representing the Dolbeault coefficient.
The vertical velocity has the required anti-linear part in every adapted
base chart. The remaining steps are obtaining the smooth decomposition
from the span condition and gluing the resulting local splittings. -/
theorem familyPushEquations
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e) (d : DbarCoefficients n m S Y)
    (hV : SmoothReferenceLift P U V)
    (hk : ∀ (a : U.coord.source) (u : Coord n),
      InfinitesimalUnitary M (fun j x => V a j x u))
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (G : TotalModel n m → TotalModel n m) :
    let p := productPoint P a.val x i j
    let F := familyChart P U e i j x
    let W := referenceVelocity P U V i j x
    let H := pushLift F G W
    Frame M i j (P.chart j x.val).1 F G p →
    ContDiffAt ℝ ∞ F p → ContDiffAt ℝ ∞ G (F p) →
    (∀ u : Coord n, coefficient P d i F G p (ballVector U i.1 a u) =
      V a j x ((2 : ℝ)⁻¹ • u) +
        P.J j (P.chart j x.val) (V a j x ((2 : ℝ)⁻¹ • (Complex.I • u)))) →
    ContDiffAt ℝ ∞ H (F p) ∧
    (∀ b, H (F p) b = fderiv ℝ F p (b,W p b)) ∧
    (∀ b, (H (F p) b).1 = b) ∧
    (∀ b, d i (F p) b = (2 : ℝ)⁻¹ •
      ((H (F p) b).2 + P.J i (F p) (H (F p) (Complex.I • b)).2)) ∧
    (∀ b : Coord n, ∀ v w : Coord m,
      let L := fun z => H z b
      fderiv ℝ (tensor M i) (F p,(0,v),(0,w))
        (L (F p),fderiv ℝ L (F p) (0,v),fderiv ℝ L (F p) (0,w)) = 0) := by
  intro p F W H h hF hG hcoeff
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have ht := P.inBase i _ hi
    rw [hs.1 (a,x)] at ht
    exact ht
  have hbase : baseParam U i.1 p.1 = a := (baseParam_near U i.1 a ha).1
  have hslice : slice P x j p.2 = x := sliceCenter P x j hj
  have hpush : ∀ᶠ q in 𝓝 p, ∀ b, H (F q) b = fderiv ℝ F q (b,W q b) := by
    filter_upwards [h.gf] with q hq
    intro b
    change fderiv ℝ F (G (F q)) (b,W (G (F q)) b) = _
    rw [hq]
  have hH : ContDiffAt ℝ ∞ H (F p) := by
    apply smoothLinearFamily
    let z := (F p,(0 : Coord n))
    have hg : ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n => G r.1) z :=
      hG.comp z contDiff_fst.contDiffAt
    have hb : ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n => r.2) z :=
      contDiff_snd.contDiffAt
    have hdF : ContDiffAt ℝ ∞ (fderiv ℝ F) (G (F p)) := by
      rw [h.gf.self_of_nhds]
      exact hF.fderiv_right (m := ∞) (by simp)
    have hw : ContDiffAt ℝ ∞ (fun r : TotalModel n m × Coord n => W r.1 r.2)
        (G (F p),0) := by
      rw [h.gf.self_of_nhds]
      exact referenceVelocitySmooth hV a x i j ha hj 0
    have hw' := hw.comp z (hg.prodMk hb)
    have hpair := hb.prodMk hw'
    have heval := (hdF.comp z hg).clm_apply hpair
    exact heval
  refine ⟨hH,hpush.self_of_nhds,?_,?_⟩
  · intro b
    let π := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
    have he : ⇑π ∘ F =ᶠ[𝓝 p] ⇑π := by
      filter_upwards [h.gf,hF.continuousAt.eventually h.over] with q hq hq'
      exact hq'.symm.trans (congrArg Prod.fst hq)
    have hd := (π.hasFDerivAt.comp p (hF.differentiableAt (by simp)).hasFDerivAt).unique
      (π.hasFDerivAt.congr_of_eventuallyEq he)
    rw [hpush.self_of_nhds b]
    exact congrArg (fun D : TotalModel n m →L[ℝ] Coord n => D (b,W p b)) hd
  · refine h.pushEquations (H := H) (W := fun q b => W q b) d
      (hH.differentiableAt (by simp)) hpush ?_ ?_
    · intro b
      let u := toBall U i.1 p.1 b
      have hu : ballVector U i.1 a u = b := ballVector_toBall U i.1 a ha b
      have hI : toBall U i.1 p.1 (Complex.I • b) = Complex.I • u := by
        have ht := toBall_ballVector U i.1 a ha (Complex.I • u)
        rw [ballVector_I U i.1 a ha u,hu] at ht
        exact ht
      have hw (v : Coord n) : W p v = V a j x (toBall U i.1 p.1 v) := by
        change V (baseParam U i.1 p.1) j (slice P x j p.2) (toBall U i.1 p.1 v) = _
        rw [hbase,hslice]
      have hc := hcoeff u
      rw [hu,map_smul (V a j x) (2 : ℝ)⁻¹ u,
        map_smul (V a j x) (2 : ℝ)⁻¹ (Complex.I • u),
        map_smul (P.J j (P.chart j x.val)) (2 : ℝ)⁻¹,← smul_add] at hc
      change coefficient P d i F G p b = (2 : ℝ)⁻¹ •
        (W p b + P.J j (P.chart j x.val) (W p (Complex.I • b)))
      rw [hw b,hw (Complex.I • b),hI]
      exact hc
    · intro b
      let u := toBall U i.1 p.1 b
      have hw : (fun y => W (p.1,y) b) = (fun y => V a j (slice P x j y) u) := by
        funext y
        change V (baseParam U i.1 p.1) j (slice P x j y) u = _
        rw [hbase]
      change KillsAt (sliceReading M j (P.chart j x.val).1) (fun y => W (p.1,y) b) p.2
      rw [hw]
      exact (hk a u j x hj).2.2

/-- The pushed real splitting at a point, expressed using only the forward
product differential. Its definition is independent of an inverse germ. -/
def pushedAt (P : ComplexBundle n m Y f) (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m)
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y) :
    Coord n →L[ℝ] TotalModel n m :=
  let p := productPoint P a.val x i j
  (fderiv ℝ (familyChart P U e i j x) p).comp
    ((ContinuousLinearMap.id ℝ (Coord n)).prod ((V a j x).comp (toBall U i.1 p.1)))

/-- Li–Sheng, Proposition 4.10, forward direction. The local real lifts
constructed in a unitary product have the required transformation law
in adapted total charts. In particular their values are independent of
the reference slice chart. Smooth decomposition of the Dolbeault
coefficient and global gluing remain separate steps. -/
theorem pushedAt_change
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (hk : ∀ (a : U.coord.source) (u : Coord n),
      InfinitesimalUnitary M (fun j x => V a j x u))
    (a : U.coord.source) (x : FiberAt f o) (i j i' j' : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (hi' : (e (a,x)).val ∈ (P.chart i').source)
    (hj' : x.val ∈ (P.chart j').source) (b : Coord n) :
    pushedAt P U e V a x i' j'
        (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) i'.1) a.val b) =
      transitionD (P.chart i) (P.chart i') (e (a,x)).val
        (pushedAt P U e V a x i j b) := by
  let p := productPoint P a.val x i j
  let p' := productPoint P a.val x i' j'
  let F := familyChart P U e i j x
  let F' := familyChart P U e i' j' x
  let B := fun t => chartAt (Coord n) i'.1 ((chartAt (Coord n) i.1).symm t)
  let R := sliceTransition P x j j'
  let L := fun z => P.chart i' ((P.chart i).symm z)
  let D := transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) i'.1) a.val
  obtain ⟨eb₀,er₀,h₀,hb₀,hr₀,hl₀,hcomm⟩ :=
    familySquare e hs T he hu a x i j i' j' hi hj hi' hj'
  have eb : B p.1 = p'.1 := eb₀
  have er : R p.2 = p'.2 := er₀
  have h0 : F p = P.chart i (e (a,x)).val := h₀
  have hb : DifferentiableAt ℝ B p.1 := hb₀
  have hr : DifferentiableAt ℝ R p.2 := hr₀
  have hl : DifferentiableAt ℝ L (F p) := hl₀
  obtain ⟨_,_,_,hF₀,_⟩ := familyFrameAt e hs T he hu a x i j hi hj
  obtain ⟨_,_,_,hF₁,_⟩ := familyFrameAt e hs T he hu a x i' j' hi' hj'
  have hF : DifferentiableAt ℝ F p := hF₀.differentiableAt (by simp)
  have hF' : DifferentiableAt ℝ F' (B p.1,R p.2) := by
    rw [eb,er]
    exact hF₁.differentiableAt (by simp)
  let K : TotalModel n m → TotalModel n m := fun q => (B q.1,R q.2)
  have hB := hb.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt
  have hR := hr.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ (Coord n) (Coord m)).hasFDerivAt
  have hleft := hF'.hasFDerivAt.comp p (hB.prodMk hR)
  have hright := hl.hasFDerivAt.comp p hF.hasFDerivAt
  have heq : F' ∘ K =ᶠ[𝓝 p] L ∘ F := hcomm
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have ht := P.inBase i _ hi
    rw [hs.1 (a,x)] at ht
    exact ht
  have ha' : a.val ∈ (chartAt (Coord n) i'.1).source := by
    have ht := P.inBase i' _ hi'
    rw [hs.1 (a,x)] at ht
    exact ht
  let u := toBall U i.1 p.1 b
  have hu₀ : ballVector U i.1 a u = b := ballVector_toBall U i.1 a ha b
  have hu₁ : D b = ballVector U i'.1 a u := by
    have ht := ballVector_change U a i.1 i'.1 ha ha' u
    rw [hu₀] at ht
    exact ht
  have hu₂ : toBall U i'.1 p'.1 (D b) = u := by
    rw [hu₁]
    exact toBall_ballVector U i'.1 a ha' u
  have hv : fderiv ℝ R p.2 (V a j x u) = V a j' x u :=
    (hk a u j x hj).1 j' hj'
  have h := congrArg (fun Q : TotalModel n m →L[ℝ] TotalModel n m =>
    Q (b,V a j x u)) hd
  change fderiv ℝ F' (B p.1,R p.2) (D b,fderiv ℝ R p.2 (V a j x u)) =
    fderiv ℝ L (F p) (fderiv ℝ F p (b,V a j x u)) at h
  rw [eb,er,hv,h0] at h
  change fderiv ℝ F' p' (D b,V a j' x (toBall U i'.1 p'.1 (D b))) =
    fderiv ℝ L (P.chart i (e (a,x)).val) (fderiv ℝ F p (b,V a j x u))
  rw [hu₂]
  exact h

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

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
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {o c : S} {U : CoordinateBall n c}
  {V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m}

private theorem selfTransition {Z : Type u} [TopologicalSpace Z]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : OpenPartialHomeomorph Z E) (x : Z) (hx : x ∈ C.source) (v : E) :
    transitionD C C x v = v := by
  have he : (fun z => C (C.symm z)) =ᶠ[𝓝 (C x)]
      ⇑(ContinuousLinearMap.id ℝ E) := by
    filter_upwards [C.open_target.eventually_mem (C.map_source hx)] with z hz
    exact C.right_inv hz
  unfold transitionD
  rw [he.fderiv_eq,(ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv]
  rfl

/-- The values of the pushed splitting in every adapted chart, restricted
only to the preimage of the ball. -/
private def RepresentsPush (P : ComplexBundle n m Y f) (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (V : U.coord.source → S × Y → FiberAt f o → Coord n →L[ℝ] Coord m)
    (H : S × Y → TotalModel n m → Coord n →L[ℝ] TotalModel n m) : Prop :=
  ∀ (a : U.coord.source) (x : FiberAt f o) (i j : S × Y),
    (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
    H i (P.chart i (e (a,x)).val) = pushedAt P U e V a x i j

private theorem choosePush
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    (hk : ∀ (a : U.coord.source) (u : Coord n),
      InfinitesimalUnitary M (fun j x => V a j x u)) :
    ∃ H, RepresentsPush P U e V H := by
  classical
  have hex (i : S × Y) (z : TotalModel n m) :
      ∃ D : Coord n →L[ℝ] TotalModel n m,
        ∀ (a : U.coord.source) (x : FiberAt f o) (j : S × Y),
          (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
          P.chart i (e (a,x)).val = z → D = pushedAt P U e V a x i j := by
    by_cases h : ∃ (a : U.coord.source) (x : FiberAt f o) (j : S × Y),
        (e (a,x)).val ∈ (P.chart i).source ∧ x.val ∈ (P.chart j).source ∧
        P.chart i (e (a,x)).val = z
    · obtain ⟨a,x,j,hi,hj,hz⟩ := h
      refine ⟨pushedAt P U e V a x i j,?_⟩
      intro a' x' j' hi' hj' hz'
      have hp : (a,x) = (a',x') :=
        e.injective (Subtype.ext ((P.chart i).injOn hi hi' (hz.trans hz'.symm)))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
        have ht := P.inBase i _ hi
        rw [hs.1 (a,x)] at ht
        exact ht
      apply ContinuousLinearMap.ext
      intro b
      have hv := pushedAt_change e hs T he hu hk a x i j i j' hi hj hi hj' b
      rw [selfTransition _ _ ha,selfTransition _ _ hi] at hv
      exact hv.symm
    · refine ⟨0,?_⟩
      intro a x j hi hj hz
      exact (h ⟨a,x,j,hi,hj,hz⟩).elim
  refine ⟨fun i z => (hex i z).choose,?_⟩
  intro a x i j hi hj
  exact (hex i _).choose_spec a x j hi hj rfl

/-- The pointwise choice agrees on a neighborhood with the pushforward
through one fixed smooth inverse chart. This gives the germ needed for
both smoothness and the vertical Lie derivative. -/
private theorem pushGerm
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a))
    {H : S × Y → TotalModel n m → Coord n →L[ℝ] TotalModel n m}
    (hH : RepresentsPush P U e V H)
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source)
    (hj : x.val ∈ (P.chart j).source)
    (G : TotalModel n m → TotalModel n m) :
    let p := productPoint P a.val x i j
    let F := familyChart P U e i j x
    Frame M i j (P.chart j x.val).1 F G p →
    H i =ᶠ[𝓝 (F p)] pushLift F G (referenceVelocity P U V i j x) := by
  intro p F h
  have ha : a.val ∈ (chartAt (Coord n) i.1).source := by
    have ht := P.inBase i _ hi
    rw [hs.1 (a,x)] at ht
    exact ht
  obtain ⟨hb0,hb⟩ := baseParam_near U i.1 a ha
  have hcenter : (baseParam U i.1 p.1,slice P x j p.2) = (a,x) :=
    Prod.ext hb0 (sliceCenter P x j hj)
  have hi₀ : (e (baseParam U i.1 p.1,slice P x j p.2)).val ∈
      (P.chart i).source := by
    rw [hcenter]
    exact hi
  have hd : ContDiff ℝ ∞ (fun v : Coord m => ((P.chart j x.val).1,v)) :=
    contDiff_const.prodMk contDiff_id
  have hn : ∀ᶠ v in 𝓝 p.2, ((P.chart j x.val).1,v) ∈ (P.chart j).target :=
    hd.continuous.continuousAt.eventually
      ((P.chart j).open_target.eventually_mem ((P.chart j).map_source hj))
  have hy : ∀ᶠ v in 𝓝 p.2, (slice P x j v).val ∈ (P.chart j).source ∧
      P.chart j (slice P x j v).val = ((P.chart j x.val).1,v) :=
    hn.mono fun v hv => sliceChart P x j hj v hv
  have hf := familyForward e hs T he hu i j (P.chart j x.val).1 p
    (baseParam U i.1) (slice P x j) hb hy hi₀
  have hfst : ContinuousAt (@Prod.fst (Coord n) (Coord m)) p := continuousAt_fst
  have hsnd : ContinuousAt (@Prod.snd (Coord n) (Coord m)) p := continuousAt_snd
  have hq : ∀ᶠ q in 𝓝 p,
      H i (F q) = (fderiv ℝ F q).comp
        ((ContinuousLinearMap.id ℝ (Coord n)).prod (referenceVelocity P U V i j x q)) := by
    filter_upwards [hf,hfst.eventually hb,hsnd.eventually hy] with q hqi hqb hqy
    let a' := baseParam U i.1 q.1
    let x' := slice P x j q.2
    have hi' : (e (a',x')).val ∈ (P.chart i).source := hqi.1
    have hj' : x'.val ∈ (P.chart j).source := hqy.1
    have hp : productPoint P a'.val x' i j = q := by
      have hsecond := congrArg Prod.snd hqy.2
      exact Prod.ext hqb.2 hsecond
    have hg := familyChart_germ P U e i j x x' q hj hj' hqy.2
    have hv := hH a' x' i j hi' hj'
    unfold pushedAt at hv
    dsimp only at hv
    rw [hp,hg.fderiv_eq] at hv
    exact hv
  have ht := h.smoothG.continuousAt.tendsto
  rw [h.gf.self_of_nhds] at ht
  filter_upwards [h.fg,ht.eventually hq] with z hz hqz
  rw [hz] at hqz
  exact hqz

/-- Li–Sheng, Proposition 4.10, forward direction. Assemble the real
horizontal lifts over one unitary ball in all adapted charts. The projection,
overlap, Dolbeault and tensor equations hold on the whole preimage of the
ball. Smooth choice from the complex span and global gluing remain separate. -/
theorem existsLocalRealLift
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o → FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val)
    (hu : ∀ a, IsUnitary M (T a)) (d : DbarCoefficients n m S Y)
    (hV : SmoothReferenceLift P U V)
    (hk : ∀ (a : U.coord.source) (u : Coord n),
      InfinitesimalUnitary M (fun j x => V a j x u))
    (hcoeff : ∀ (a : U.coord.source) (u : Coord n) (x : FiberAt f o) (i j : S × Y),
      (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
      ∀ G, Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
        (productPoint P a.val x i j) →
      coefficient P d i (familyChart P U e i j x) G
        (productPoint P a.val x i j) (ballVector U i.1 a u) =
        V a j x ((2 : ℝ)⁻¹ • u) +
          P.J j (P.chart j x.val) (V a j x ((2 : ℝ)⁻¹ • (Complex.I • u)))) :
    ∃ H : S × Y → TotalModel n m → Coord n →L[ℝ] TotalModel n m,
      (∀ (i : S × Y) (y : X), f y ∈ U.coord.source → y ∈ (P.chart i).source →
        let z := P.chart i y
        ContDiffAt ℝ ∞ (H i) z ∧
        (∀ b, P.projectionD i y (H i z b) = b) ∧
        (∀ b, d i z b = (2 : ℝ)⁻¹ •
          ((H i z b).2 + P.J i z (H i z (Complex.I • b)).2)) ∧
        (∀ b : Coord n, ∀ v w : Coord m,
          let L := fun t => H i t b
          fderiv ℝ (tensor M i) (z,(0,v),(0,w))
            (L z,fderiv ℝ L z (0,v),fderiv ℝ L z (0,w)) = 0)) ∧
      ∀ (i i' : S × Y) (y : X), f y ∈ U.coord.source →
        y ∈ (P.chart i).source → y ∈ (P.chart i').source → ∀ b,
        H i' (P.chart i' y)
          (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) i'.1) (f y) b) =
        transitionD (P.chart i) (P.chart i') y (H i (P.chart i y) b) := by
  obtain ⟨H,hH⟩ := choosePush e hs T he hu hk
  refine ⟨H,?_,?_⟩
  · intro i y hy hi
    obtain ⟨⟨a,x⟩,hax⟩ := e.surjective ⟨y,hy⟩
    have ey : (e (a,x)).val = y := congrArg Subtype.val hax
    subst y
    obtain ⟨j,hj⟩ := P.covers x.val
    obtain ⟨h0,G,h,hF,hG⟩ := familyFrameAt e hs T he hu a x i j hi hj
    let p := productPoint P a.val x i j
    let F := familyChart P U e i j x
    let K := pushLift F G (referenceVelocity P U V i j x)
    have hg : H i =ᶠ[𝓝 (F p)] K := pushGerm e hs T he hu hH a x i j hi hj G h
    obtain ⟨hK,_,hproj,hind,hpres⟩ := familyPushEquations e hs d hV hk a x i j hi hj G
      h hF hG (fun u => hcoeff a u x i j hi hj G h)
    have hz : F p = P.chart i (e (a,x)).val := h0
    dsimp only
    rw [← hz]
    refine ⟨hK.congr_of_eventuallyEq hg,?_,?_,?_⟩
    · intro b
      rw [projection P i _ hi,hg.self_of_nhds]
      exact hproj b
    · intro b
      rw [hg.self_of_nhds]
      exact hind b
    · intro b v w
      have hb : (fun t => H i t b) =ᶠ[𝓝 (F p)] (fun t => K t b) := by
        filter_upwards [hg] with t ht
        rw [ht]
      change fderiv ℝ (tensor M i) (F p,(0,v),(0,w))
        (H i (F p) b,fderiv ℝ (fun t => H i t b) (F p) (0,v),
          fderiv ℝ (fun t => H i t b) (F p) (0,w)) = 0
      rw [hg.self_of_nhds,hb.fderiv_eq]
      exact hpres b v w
  · intro i i' y hy hi hi' b
    obtain ⟨⟨a,x⟩,hax⟩ := e.surjective ⟨y,hy⟩
    have ey : (e (a,x)).val = y := congrArg Subtype.val hax
    subst y
    obtain ⟨j,hj⟩ := P.covers x.val
    rw [hH a x i j hi hj,hH a x i' j hi' hj,hs.1 (a,x)]
    exact pushedAt_change e hs T he hu hk a x i j i' j hi hj hi' hj b

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end
