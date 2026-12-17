import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedLiftChartChange
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.HolomorphicConnections.AssociatedLiftChartChange

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.HolomorphicConnections.QuotientRecovery

/- Li–Sheng, arXiv:2602.13838v3, §3, Corollary 3.2, source line 1106.
   This is the local recovery step in the surjectivity assertion.
   We construct the quotient projection in holomorphic quotient charts,
   compare the associated atlases, and recover the coefficients of a
   splitting on the original associated bundle. The imported rho is the
   differential at 1 of h ↦ h • y, with the velocity convention exp(tξ) • y.
   The vertical component of the horizontal lift has a negative sign. -/

universe u

private theorem prodFirst (M N : ComplexManifold.{u}) (p : M.carrier × N.carrier) :
    MDifferentiableAt ((MI M).prod (MI N)) (MI M)
      (fun z : M.carrier × N.carrier => z.1) p := by
  have h : ContMDiffAt ((MI M).prod (MI N)) (MI M) ⊤
      (fun z : M.carrier × N.carrier => z.1) p := contMDiff_fst p
  exact h.mdifferentiableAt (by simp)

private theorem prodSecond (M N : ComplexManifold.{u}) (p : M.carrier × N.carrier) :
    MDifferentiableAt ((MI M).prod (MI N)) (MI N)
      (fun z : M.carrier × N.carrier => z.2) p := by
  have h : ContMDiffAt ((MI M).prod (MI N)) (MI N) ⊤
      (fun z : M.carrier × N.carrier => z.2) p := contMDiff_snd p
  exact h.mdifferentiableAt (by simp)

/-- Change tangent coordinates from chart j to chart i at x. -/
def jac (M : ComplexManifold.{u}) (i j x : M.carrier) : TLin M M :=
  fderiv ℂ ((chartAt M.model i) ∘ (chartAt M.model j).symm)
    (chartAt M.model j x)

private theorem jac_center (M : ComplexManifold.{u}) (x : M.carrier) (v : M.model) :
    jac M x x x v = v := by
  let e := chartAt M.model x
  have hs : x ∈ e.source := mem_chart_source M.model x
  have h : (e ∘ e.symm) =ᶠ[𝓝 (e x)] (id : M.model → M.model) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hs)] with z hz
    exact e.right_inv hz
  have hd : fderiv ℂ (e ∘ e.symm) (e x) =
      fderiv ℂ (id : M.model → M.model) (e x) := by
    apply Filter.EventuallyEq.fderiv_eq
    exact h
  change fderiv ℂ (e ∘ e.symm) (e x) v = v
  rw [hd, fderiv_id]
  rfl

def patch (B : ComplexManifold.{u}) (W : Set B.carrier) (b : B.carrier) :
    Set B.carrier := W ∩ (chartAt B.model b).source

def unpatch (B : ComplexManifold.{u}) (W : Set B.carrier) (b : B.carrier)
    (s : patch B W b) : W := ⟨s.val, s.property.1⟩

def LieHol (B H : ComplexManifold.{u}) (W : Set B.carrier)
    (a : W → H.model) : Prop :=
  ∃ f : B.carrier → H.model,
    (∀ s ∈ W, MDifferentiableAt (MI B) (MI H) f s) ∧
    ∀ s : W, f s.val = a s

/-- In a product chart, the vertical field is written in the tangent model
    centered at y. The Jacobian expresses it in a fixed fiber chart. -/
def VerticalHol (B Y : ComplexManifold.{u}) (W : Set B.carrier)
    (Z : W → Y.carrier → Y.model) : Prop :=
  ∃ F : B.carrier → Y.carrier → Y.model,
    (∀ (s : W) (y : Y.carrier), F s.val y = Z s y) ∧
    ∀ s ∈ W, ∀ i : Y.carrier, ∀ y ∈ (chartAt Y.model i).source,
      MDifferentiableAt ((MI B).prod (MI Y)) (MI Y)
        (fun p : B.carrier × Y.carrier =>
          jac Y i p.2 p.2 (F p.1 p.2)) (s, y)

abbrev LieSections (B H : ComplexManifold.{u}) (W : Set B.carrier) :=
  {a : W → H.model // LieHol B H W a}

abbrev VerticalSections (B Y : ComplexManifold.{u}) (W : Set B.carrier) :=
  {Z : W → Y.carrier → Y.model // VerticalHol B Y W Z}

/-- Test a one-form on the coordinate vector fields of every base chart. -/
def OneFormHol (B H : ComplexManifold.{u}) (W : Set B.carrier)
    (a : W → TLin B H) : Prop :=
  ∀ (b : B.carrier) (v : B.model),
    LieHol B H (patch B W b)
      (fun s => a (unpatch B W b s) (jac B s.val b s.val v))

def GroupHol (B H : ComplexManifold.{u}) (W : Set B.carrier)
    (g : B.carrier → H.carrier) : Prop :=
  ∀ s ∈ W, MDifferentiableAt (MI B) (MI H) g s

def extendGauge (B H : ComplexManifold.{u}) [Group H.carrier]
    (V : Set B.carrier) (g : V → H.carrier) (s : B.carrier) : H.carrier := by
  classical
  exact if h : s ∈ V then g ⟨s, h⟩ else 1

private theorem extendGauge_at (B H : ComplexManifold.{u}) [Group H.carrier]
    (V : Set B.carrier) (g : V → H.carrier) (s : V) :
    extendGauge B H V g s.val = g s := by
  unfold extendGauge
  rw [dite_eq_left s.property]

section PrincipalCharts

variable {T B H : ComplexManifold.{u}} [Group H.carrier]

/-- The projection identity in the coercion of a principal trivialization. -/
private theorem principalFst (Q : PrincipalGeometry T B H) (i : B.carrier)
    (z : T.carrier) (hz : z ∈ (Q.chart i).source) :
    (Q.chart i z).1 = Q.projection.toFun z :=
  (Q.chart i).proj_toFun z hz

/-- Holomorphicity of a principal section in its principal trivializations. -/
def SectionHol (Q : PrincipalGeometry T B H) (W : Set B.carrier)
    (σ : W → T.carrier) : Prop :=
  (∀ s : W, Q.projection.toFun (σ s) = s.val) ∧
  ∀ i : B.carrier, ∃ r : B.carrier → H.carrier, ∀ s : W,
    σ s ∈ (Q.chart i).source →
      (Q.chart i (σ s)).2 = r s.val ∧
      MDifferentiableAt (MI B) (MI H) r s.val

/-- An ambient representative of a holomorphic section over an open set. -/
def SectionOn (Q : PrincipalGeometry T B H) (W : Set B.carrier)
    (t : B.carrier → T.carrier) : Prop :=
  ∀ s ∈ W, Q.projection.toFun (t s) = s ∧ MDifferentiableAt (MI B) (MI T) t s

private theorem restrictSection (Q : PrincipalGeometry T B H)
    {W V : Set B.carrier} (i : V ⊆ W) {σ : W → T.carrier}
    (h : SectionHol Q W σ) :
    SectionHol Q V (fun s => σ ⟨s.val, i s.property⟩) := by
  refine ⟨fun s => h.1 ⟨s.val, i s.property⟩, ?_⟩
  intro j
  obtain ⟨r, hr⟩ := h.2 j
  exact ⟨r, fun s => hr ⟨s.val, i s.property⟩⟩

private theorem multiplySection (Q : PrincipalGeometry T B H)
    {V : Set B.carrier} {σ : V → T.carrier} (h : SectionHol Q V σ)
    (g : V → H.carrier) (hg : GroupHol B H V (extendGauge B H V g)) :
    SectionHol Q V (fun s => (Q.right (g s)).toFun (σ s)) := by
  have hp (s : V) : Q.projection.toFun ((Q.right (g s)).toFun (σ s)) = s.val :=
    (Q.right_over (g s) (σ s)).trans (h.1 s)
  refine ⟨hp, ?_⟩
  intro j
  obtain ⟨r, hr⟩ := h.2 j
  refine ⟨fun z => r z * extendGauge B H V g z, ?_⟩
  intro s hs
  have hb : s.val ∈ (Q.chart j).baseSet := by
    have ht := (Q.chart j).mem_source.1 hs
    exact (hp s) ▸ ht
  have ht : σ s ∈ (Q.chart j).source :=
    (Q.chart j).mem_source.2 ((h.1 s).symm ▸ hb)
  obtain ⟨er, dr⟩ := hr s ht
  constructor
  · change (Q.chart j ((Q.right (g s)).toFun (σ s))).2 =
      r s.val * extendGauge B H V g s.val
    rw [extendGauge_at B H V g s, ← er]
    exact Q.right_label _ _ ht _
  · exact (Q.mul_hol (r s.val, extendGauge B H V g s.val)).comp s.val
      (dr.prodMk (hg s.val s.property))

structure SectionChart (Q : PrincipalGeometry T B H) (U : Set B.carrier) where
  dom : Set B.carrier
  openDom : IsOpen dom
  inside : dom ⊆ U
  sigma : dom → T.carrier
  hol : SectionHol Q dom sigma

abbrev originalChart (Q : PrincipalGeometry T B H) {U : Set B.carrier}
    (hU : IsOpen U) (σ : U → T.carrier) (hσ : SectionHol Q U σ) :
    SectionChart Q U := ⟨U, hU, fun _ h => h, σ, hσ⟩

abbrev changedChart (Q : PrincipalGeometry T B H) {U : Set B.carrier}
    (σ : U → T.carrier) (hσ : SectionHol Q U σ)
    {V : Set B.carrier} (hV : IsOpen V) (i : V ⊆ U)
    (g : V → H.carrier) (hg : GroupHol B H V (extendGauge B H V g)) :
    SectionChart Q U :=
  ⟨V, hV, i, fun s => (Q.right (g s)).toFun (σ ⟨s.val, i s.property⟩),
    multiplySection Q (restrictSection Q i hσ) g hg⟩

/-- Transitivity on a principal fiber, proved in an actual trivialization. -/
private theorem sameBase (Q : PrincipalGeometry T B H) (p z : T.carrier)
    (h : Q.projection.toFun p = Q.projection.toFun z) :
    ∃ k : H.carrier, z = (Q.right k).toFun p := by
  let i := Q.projection.toFun p
  have hp : p ∈ (Q.chart i).source := (Q.chart i).mem_source.2 (Q.covers i)
  have hz : z ∈ (Q.chart i).source := by
    apply (Q.chart i).mem_source.2
    rw [← h]
    exact Q.covers i
  let k := (Q.chart i p).2⁻¹ * (Q.chart i z).2
  have hr : (Q.right k).toFun p ∈ (Q.chart i).source := by
    apply (Q.chart i).mem_source.2
    rw [Q.right_over]
    exact Q.covers i
  refine ⟨k, ?_⟩
  apply (Q.chart i).toOpenPartialHomeomorph.injOn hz hr
  change Q.chart i z = Q.chart i ((Q.right k).toFun p)
  apply Prod.ext
  · rw [principalFst Q i z hz, principalFst Q i _ hr, Q.right_over, h]
  · rw [Q.right_label i p hp k]
    unfold k
    rw [← mul_assoc, mul_inv_cancel, one_mul]

end PrincipalCharts

section SheafMaps

variable (B H Y : ComplexManifold.{u}) [Group H.carrier]
  [MulAction H.carrier Y.carrier]

def TauHol (W : Set B.carrier) : Prop :=
  ∀ a : LieSections B H W,
    VerticalHol B Y W (fun s y => rho H Y y (a.val s))

def tauOn (W : Set B.carrier) (h : TauHol B H Y W)
    (a : LieSections B H W) : VerticalSections B Y W :=
  ⟨fun s y => rho H Y y (a.val s), h a⟩

end SheafMaps

section SheafCriterion

variable {T B H : ComplexManifold.{u}} [Group H.carrier]

def TauInCharts (Q : PrincipalGeometry T B H) (Y : ComplexManifold.{u})
    [MulAction H.carrier Y.carrier] : Prop :=
  ∀ W : Set B.carrier, IsOpen W → ∀ σ : W → T.carrier, SectionHol Q W σ →
    ∃ h : TauHol B H Y W, Function.Bijective (tauOn B H Y W h)

/-- Injectivity on sections separates Lie algebra elements jointly over Y. -/
private theorem separates {Y : ComplexManifold.{u}} [MulAction H.carrier Y.carrier]
    {Q : PrincipalGeometry T B H} {U : Set B.carrier}
    (hτ : TauInCharts Q Y) (c : SectionChart Q U) (s : c.dom)
    {u v : H.model} (h : ∀ y : Y.carrier, rho H Y y u = rho H Y y v) : u = v := by
  obtain ⟨good, bij⟩ := hτ c.dom c.openDom c.sigma c.hol
  let k : H.model → LieSections B H c.dom := fun w =>
    ⟨fun _ => w, ⟨fun _ => w, fun _ _ => mdifferentiableAt_const, fun _ => rfl⟩⟩
  have e : tauOn B H Y c.dom good (k u) = tauOn B H Y c.dom good (k v) := by
    apply Subtype.ext
    funext t y
    exact h y
  exact congrArg (fun a : LieSections B H c.dom => a.val s) (bij.1 e)

end SheafCriterion

section GroupCalculus

variable {T B H : ComplexManifold.{u}} [Group H.carrier]

private theorem conjugationHol (Q : PrincipalGeometry T B H) (k x : H.carrier) :
    MDifferentiableAt (MI H) (MI H) (inverseConjugation H k) x := by
  have hl : MDifferentiableAt (MI H) (MI H)
      (fun z : H.carrier => k⁻¹ * z) (x * k) :=
    (Q.mul_hol (k⁻¹, x * k)).comp (x * k)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  exact hl.comp x (Q.rightMultiplication_holomorphic k x)

private theorem undoAd (Q : PrincipalGeometry T B H) (k : H.carrier) (w : H.model) :
    adInv H k (adInv H k⁻¹ w) = w := by
  have e : inverseConjugation H k ∘ inverseConjugation H k⁻¹ = id := by
    funext z
    change k⁻¹ * (((k⁻¹)⁻¹ * (z * k⁻¹)) * k) = z
    rw [inv_inv, mul_assoc k (z * k⁻¹) k, mul_assoc z k⁻¹ k,
      inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul]
  have e1 : inverseConjugation H k⁻¹ 1 = 1 := by
    unfold inverseConjugation
    rw [one_mul, inv_mul_cancel]
  have h := modelD_comp_self H (inverseConjugation H k⁻¹)
    (inverseConjugation H k) 1 (conjugationHol Q k⁻¹ 1)
    (conjugationHol Q k (inverseConjugation H k⁻¹ 1)) w
  rw [e, modelD_id, e1] at h
  exact h.symm

private theorem leftLog (Q : PrincipalGeometry T B H)
    (k : B.carrier → H.carrier) (s : B.carrier) (v : B.model) :
    adInv H (k s) (rightLogDerivative (B := B) H k s v) =
      modelD H H (fun z => (k s)⁻¹ * z) (k s) (modelD B H k s v) := by
  let h := k s
  let r : H.carrier → H.carrier := fun z => z * h⁻¹
  have er : r h = 1 := mul_inv_cancel h
  have ec : inverseConjugation H h ∘ r = (fun z : H.carrier => h⁻¹ * z) := by
    funext z
    change h⁻¹ * ((z * h⁻¹) * h) = h⁻¹ * z
    rw [mul_assoc z h⁻¹ h, inv_mul_cancel, mul_one]
  have d := modelD_comp_self H r (inverseConjugation H h) h
    (Q.rightMultiplication_holomorphic h⁻¹ h) (conjugationHol Q h (r h))
    (modelD B H k s v)
  rw [ec, er] at d
  exact d.symm

end GroupCalculus

section BalancedProducts

variable {R B G : ComplexManifold.{u}} [Group G.carrier]

abbrev Associated (P : PrincipalGeometry R B G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] := Quot (balanced P Y)

def baseOf (P : PrincipalGeometry R B G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] : Associated P Y → B.carrier := by
  refine Quot.lift (fun p : R.carrier × Y.carrier => P.projection.toFun p.1) ?_
  intro p z h
  obtain ⟨g, hz, _⟩ := h
  exact ((congrArg P.projection.toFun hz).trans (P.right_over g p.1)).symm

abbrev Above (P : PrincipalGeometry R B G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] (U : Set B.carrier) :=
  {x : Associated P Y // baseOf P Y x ∈ U}

variable (P : PrincipalGeometry R B G) (Y : ComplexManifold.{u})
  [MulAction G.carrier Y.carrier]

/-- The associated product atlas and its transport by a map e. A
    parameterization belongs to the atlas exactly when it is locally
    induced by holomorphic sections of the given principal bundle. -/
def LocalParams {Z : Type*} (e : Associated P Y → Z) (W : Set B.carrier)
    (f : W → Y.carrier → Z) : Prop :=
  ∀ s : W, ∃ V : Set B.carrier, IsOpen V ∧ s.val ∈ V ∧
    ∃ t : B.carrier → R.carrier, SectionOn P V t ∧
      ∀ r : W, r.val ∈ V → ∀ y : Y.carrier,
        f r y = e (bundleQ P Y (t r.val, y))

/-- A section given in principal coordinates has local holomorphic
    representatives obtained by the inverse principal trivializations. -/
theorem sectionParams {Z : Type*} (e : Associated P Y → Z)
    {W : Set B.carrier} (ho : IsOpen W) (σ : W → R.carrier)
    (hσ : SectionHol P W σ) :
    LocalParams P Y e W (fun s y => e (bundleQ P Y (σ s, y))) := by
  intro s
  let b := s.val
  let V := W ∩ (P.chart b).baseSet
  obtain ⟨r, hr⟩ := hσ.2 b
  let t : B.carrier → R.carrier := fun z =>
    (P.chart b).toOpenPartialHomeomorph.symm (z, r z)
  have hv (w : W) (hw : w.val ∈ V) :
      t w.val = σ w ∧ MDifferentiableAt (MI B) (MI G) r w.val := by
    have hm : σ w ∈ (P.chart b).source := by
      apply (P.chart b).mem_source.2
      rw [hσ.1 w]
      exact hw.2
    obtain ⟨er, dr⟩ := hr w hm
    have hc : P.chart b (σ w) = (w.val, r w.val) :=
      Prod.ext ((principalFst P b _ hm).trans (hσ.1 w)) er
    have hi := (P.chart b).toOpenPartialHomeomorph.left_inv hm
    change (P.chart b).toOpenPartialHomeomorph.symm (P.chart b (σ w)) = σ w at hi
    rw [hc] at hi
    exact ⟨hi, dr⟩
  refine ⟨V, ho.inter (P.chart b).open_baseSet, ⟨s.property, P.covers b⟩,
    t, ?_, ?_⟩
  · intro z hz
    have dr := (hv ⟨z, hz.1⟩ hz).2
    have hi : MDifferentiableAt (MI B) (MI B) (id : B.carrier → B.carrier) z :=
      mdifferentiableAt_id
    have hm : (z, r z) ∈ (P.chart b).target := (P.chart b).mem_target.2 hz.2
    exact ⟨(P.chart b).proj_symm_apply' hz.2,
      (P.inverse b (z, r z) hm).comp z (hi.prodMk dr)⟩
  · intro w hw y
    rw [(hv w hw).1]

private theorem realized {W : Set B.carrier} {f : W → Y.carrier → Associated P Y}
    (h : LocalParams P Y id W f) (s : W) :
    ∃ p : R.carrier, P.projection.toFun p = s.val ∧
      ∀ y : Y.carrier, f s y = bundleQ P Y (p, y) := by
  obtain ⟨V, _, hs, t, ht, he⟩ := h s
  exact ⟨t s.val, (ht s.val hs).1, he s hs⟩

private theorem paramBase {W : Set B.carrier} {f : W → Y.carrier → Associated P Y}
    (h : LocalParams P Y id W f) (s : W) (y : Y.carrier) :
    baseOf P Y (f s y) = s.val := by
  obtain ⟨p, hp, e⟩ := realized P Y h s
  rw [e y]
  exact hp

/-- A fiber coordinate descends through the balanced relation. The
    arbitrary value off the trivializing neighborhood is never used. -/
private def readFiber (i : B.carrier) (d : Y.carrier) : Associated P Y → Y.carrier := by
  classical
  refine Quot.lift (fun p : R.carrier × Y.carrier =>
    if P.projection.toFun p.1 ∈ (P.chart i).baseSet then
      (P.chart i p.1).2 • p.2 else d) ?_
  intro p z h
  obtain ⟨k, hk, hy⟩ := h
  rw [hk, P.right_over]
  by_cases hs : P.projection.toFun p.1 ∈ (P.chart i).baseSet
  · simp only [ite_eq_left hs, hy, P.right_label i p.1 ((P.chart i).mem_source.2 hs) k,
      mul_smul]
  · simp only [ite_eq_right hs]

private theorem fiberInjective (p : R.carrier) :
    Function.Injective (fun y : Y.carrier => bundleQ P Y (p, y)) := by
  classical
  intro y z h
  let i := P.projection.toFun p
  have ev (w : Y.carrier) : readFiber P Y i y (bundleQ P Y (p, w)) =
      (P.chart i p).2 • w := by
    change (if P.projection.toFun p ∈ (P.chart i).baseSet then
      (P.chart i p).2 • w else y) = (P.chart i p).2 • w
    exact ite_eq_left (P.covers i)
  have e := congrArg (readFiber P Y i y) h
  change readFiber P Y i y (bundleQ P Y (p, y)) =
    readFiber P Y i y (bundleQ P Y (p, z)) at e
  rw [ev y, ev z] at e
  have cancel (w : Y.carrier) :
      (P.chart i p).2⁻¹ • ((P.chart i p).2 • w) = w := by
    rw [← mul_smul, inv_mul_cancel, one_smul]
  exact (cancel y).symm.trans ((congrArg (fun w : Y.carrier =>
    (P.chart i p).2⁻¹ • w) e).trans (cancel z))

private theorem fiberSurjective (p : R.carrier) (x : Associated P Y)
    (h : P.projection.toFun p = baseOf P Y x) :
    ∃ y : Y.carrier, bundleQ P Y (p, y) = x := by
  revert h
  refine Quot.inductionOn x ?_
  rintro ⟨z, y⟩ h
  obtain ⟨k, hk⟩ := sameBase P p z h
  exact ⟨k • y, Quot.sound (show balanced P Y (p, k • y) (z, y) from
    ⟨k, hk, rfl⟩)⟩

/-- Each locally induced product parameterization covers the whole
    inverse image of its domain, bijectively. -/
def frameEquiv {W : Set B.carrier} (f : W → Y.carrier → Associated P Y)
    (h : LocalParams P Y id W f) : (W × Y.carrier) ≃ Above P Y W := by
  let F : W × Y.carrier → Above P Y W := fun z =>
    ⟨f z.1 z.2, by rw [paramBase P Y h z.1 z.2]; exact z.1.property⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨s, y⟩ ⟨t, z⟩ he
    have e : f s y = f t z := congrArg (fun x : Above P Y W => x.val) he
    have b := congrArg (baseOf P Y) e
    rw [paramBase P Y h s y, paramBase P Y h t z] at b
    have st : s = t := Subtype.ext b
    subst t
    obtain ⟨p, _, ep⟩ := realized P Y h s
    rw [ep y, ep z] at e
    exact congrArg (fun w : Y.carrier => (s, w)) (fiberInjective P Y p e)
  · intro x
    let s : W := ⟨baseOf P Y x.val, x.property⟩
    obtain ⟨p, hp, ep⟩ := realized P Y h s
    obtain ⟨y, hy⟩ := fiberSurjective P Y p x.val hp
    exact ⟨(s, y), Subtype.ext ((ep y).trans hy)⟩

def sectionEquiv {W : Set B.carrier} (ho : IsOpen W)
    (σ : W → R.carrier) (hσ : SectionHol P W σ) :
    (W × Y.carrier) ≃ Above P Y W :=
  frameEquiv P Y (fun s y => bundleQ P Y (σ s, y))
    (sectionParams P Y id ho σ hσ)

/-- Vertical fields on the actual inverse image, expressed in the
    tangent coordinate of the product trivialization e. -/
def VerticalAbove {W : Set B.carrier} (e : (W × Y.carrier) ≃ Above P Y W) :=
  {Z : Above P Y W → Y.model //
    VerticalHol B Y W (fun s y => Z (e (s, y)))}

/-- Both directions of the local direct-image identification. -/
def verticalCoordinates {W : Set B.carrier} (e : (W × Y.carrier) ≃ Above P Y W) :
    VerticalAbove P Y e ≃ VerticalSections B Y W where
  toFun Z := ⟨fun s y => Z.val (e (s, y)), Z.property⟩
  invFun Z := ⟨fun x => Z.val (e.symm x).1 (e.symm x).2, by
    change VerticalHol B Y W (fun s y =>
      Z.val (e.symm (e (s, y))).1 (e.symm (e (s, y))).2)
    simpa only [Equiv.symm_apply_apply] using Z.property⟩
  left_inv := by
    intro Z
    apply Subtype.ext
    funext x
    change Z.val (e (e.symm x)) = Z.val x
    rw [e.apply_symm_apply]
  right_inv := by
    intro Z
    apply Subtype.ext
    funext s y
    change Z.val (e.symm (e (s, y))).1 (e.symm (e (s, y))).2 = Z.val s y
    rw [e.symm_apply_apply]

end BalancedProducts

section OriginalBundle

variable {R B G : ComplexManifold.{u}} [Group G.carrier]

/-- The product charts of the original P-associated bundle. -/
structure ProductChart (P : PrincipalGeometry R B G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] (U : Set B.carrier) where
  dom : Set B.carrier
  openDom : IsOpen dom
  inside : dom ⊆ U
  point : dom → Y.carrier → Associated P Y
  valid : LocalParams P Y id dom point

abbrev LiftMap (B Y : ComplexManifold.{u}) := B.model →L[ℂ] (B.model × Y.model)

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
  {P : PrincipalGeometry R B G} {U : Set B.carrier}

def chartPoint (c : ProductChart P Y U) (s : c.dom) (y : Y.carrier) : Above P Y U :=
  ⟨c.point s y, by
    rw [paramBase P Y c.valid s y]
    exact c.inside s.property⟩

/-- Tangent representatives at x agree by the differential of each actual
    holomorphic coordinate transformation between the product charts.
    All data in this definition belong to P ×_G Y. -/
def IsTangent (x : Above P Y U)
    (w : ∀ (c : ProductChart P Y U) (s : c.dom) (y : Y.carrier),
      chartPoint c s y = x → B.model × Y.model) : Prop :=
  ∀ (c d : ProductChart P Y U) (V : Set B.carrier), IsOpen V →
    ∀ (i : V ⊆ c.dom) (j : V ⊆ d.dom)
      (F : B.carrier × Y.carrier → B.carrier × Y.carrier),
      (∀ (s : V) (y : Y.carrier),
        MDifferentiableAt ((MI B).prod (MI Y)) ((MI B).prod (MI Y)) F (s.val, y) ∧
        (F (s.val, y)).1 = s.val ∧
        c.point ⟨s.val, i s.property⟩ (F (s.val, y)).2 =
          d.point ⟨s.val, j s.property⟩ y) →
      ∀ (s : V) (y : Y.carrier)
        (hc : chartPoint c ⟨s.val, i s.property⟩ (F (s.val, y)).2 = x)
        (hd : chartPoint d ⟨s.val, j s.property⟩ y = x),
        td ((MI B).prod (MI Y)) ((MI B).prod (MI Y)) F (s.val, y)
          (w d ⟨s.val, j s.property⟩ y hd) =
            w c ⟨s.val, i s.property⟩ (F (s.val, y)).2 hc

/-- A complex-linear right inverse of df at a point of the original
    associated bundle. In product coordinates df is the first projection. -/
structure SplitAt (x : Above P Y U) where
  value : ∀ (c : ProductChart P Y U) (s : c.dom) (y : Y.carrier),
    chartPoint c s y = x → LiftMap B Y
  tangent : ∀ v : B.model, IsTangent x (fun c s y h => value c s y h v)
  splits : ∀ (c : ProductChart P Y U) (s : c.dom) (y : Y.carrier)
    (h : chartPoint c s y = x) (v : B.model), (value c s y h v).1 = v

end OriginalBundle

abbrev Splitting {R B G : ComplexManifold.{u}} [Group G.carrier]
    (P : PrincipalGeometry R B G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] (U : Set B.carrier) :=
  (x : Above P Y U) → SplitAt (P := P) (Y := Y) (U := U) x

section OriginalSplitting

variable {R B G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier] {P : PrincipalGeometry R B G} {U : Set B.carrier}

def inChart (D : Splitting P Y U) (c : ProductChart P Y U)
    (s : c.dom) (y : Y.carrier) : LiftMap B Y :=
  (D (chartPoint c s y)).value c s y rfl

/-- Holomorphic splitting of the original associated projection, tested
    on the pullbacks of base coordinate vector fields. -/
def SplittingHol (D : Splitting P Y U) : Prop :=
  ∀ (c : ProductChart P Y U) (b : B.carrier) (v : B.model),
    VerticalHol B Y (patch B c.dom b)
      (fun s y => (inChart D c (unpatch B c.dom b s) y
        (jac B s.val b s.val v)).2)

private theorem value_eq (D : Splitting P Y U) (c : ProductChart P Y U)
    (s : c.dom) (y : Y.carrier) {x : Above P Y U} (h : chartPoint c s y = x) :
    (D x).value c s y h = inChart D c s y := by
  subst x
  rfl

end OriginalSplitting

section EffectiveBundle

variable {R T B G H : ComplexManifold.{u}} [Group G.carrier] [Group H.carrier]

def common (P : PrincipalGeometry R B G) (Q : PrincipalGeometry T B H)
    (i : B.carrier) : Set B.carrier :=
  (P.chart i).baseSet ∩ (Q.chart i).baseSet

private theorem commonOpen (P : PrincipalGeometry R B G) (Q : PrincipalGeometry T B H)
    (i : B.carrier) : IsOpen (common P Q i) :=
  (P.chart i).open_baseSet.inter (Q.chart i).open_baseSet

private theorem commonCenter (P : PrincipalGeometry R B G) (Q : PrincipalGeometry T B H)
    (i : B.carrier) : i ∈ common P Q i := ⟨P.covers i, Q.covers i⟩

/-- The quotient chart sends (s,k) to (s,aᵢ(s)π(k)). The offset aᵢ
    allows the chosen Q trivialization to differ from the quotient of
    the chosen P trivialization. -/
def quotientPiece (P : PrincipalGeometry R B G) (Q : PrincipalGeometry T B H)
    (π : G.carrier →* H.carrier) (a : B.carrier → B.carrier → H.carrier)
    (i : B.carrier) (p : R.carrier) : T.carrier :=
  (Q.chart i).toOpenPartialHomeomorph.symm
    ((P.chart i p).1, a i (P.chart i p).1 * π (P.chart i p).2)

/-- Every holomorphic equivariant projection over the base has this
    quotient presentation. Its offsets are the coordinates of the images
    of the local unit sections. -/
theorem quotientPresentation (P : PrincipalGeometry R B G)
    (Q : PrincipalGeometry T B H) (π : G.carrier →* H.carrier)
    (m : R.carrier → T.carrier) (dm : MDifferentiable (MI R) (MI T) m)
    (over : ∀ p, Q.projection.toFun (m p) = P.projection.toFun p)
    (equiv : ∀ p k, m ((P.right k).toFun p) = (Q.right (π k)).toFun (m p)) :
    ∃ a : B.carrier → B.carrier → H.carrier,
      (∀ i, GroupHol B H (common P Q i) (a i)) ∧
      ∀ i p, P.projection.toFun p ∈ common P Q i →
        quotientPiece P Q π a i p = m p := by
  let t : B.carrier → B.carrier → R.carrier := fun i s =>
    (P.chart i).toOpenPartialHomeomorph.symm (s, 1)
  let a : B.carrier → B.carrier → H.carrier := fun i s =>
    (Q.chart i (m (t i s))).2
  have ht (i s : B.carrier) (hs : s ∈ common P Q i) :
      P.projection.toFun (t i s) = s := (P.chart i).proj_symm_apply' hs.1
  have hq (i s : B.carrier) (hs : s ∈ common P Q i) :
      m (t i s) ∈ (Q.chart i).source := by
    apply (Q.chart i).mem_source.2
    rw [over, ht i s hs]
    exact hs.2
  refine ⟨a, ?_, ?_⟩
  · intro i s hs
    have hi : MDifferentiableAt (MI B) (MI B) (id : B.carrier → B.carrier) s :=
      mdifferentiableAt_id
    have hc : MDifferentiableAt (MI B) (MI G)
        (fun _ : B.carrier => (1 : G.carrier)) s := mdifferentiableAt_const
    have hm : (s, (1 : G.carrier)) ∈ (P.chart i).target :=
      (P.chart i).mem_target.2 hs.1
    have dt : MDifferentiableAt (MI B) (MI R) (t i) s :=
      (P.inverse i (s, 1) hm).comp s (hi.prodMk hc)
    exact (prodSecond B H (Q.chart i (m (t i s)))).comp s
      ((Q.forward i _ (hq i s hs)).comp s ((dm _).comp s dt))
  · intro i p hp
    let s := P.projection.toFun p
    have h0 : t i s ∈ (P.chart i).source := by
      apply (P.chart i).mem_source.2
      rw [ht i s hp]
      exact hp.1
    have et : P.chart i (t i s) = (s, 1) := (P.chart i).apply_symm_apply' hp.1
    obtain ⟨k, hk⟩ := sameBase P (t i s) p (ht i s hp)
    have ek : (P.chart i p).2 = k := by
      rw [hk, P.right_label i _ h0 k, et, one_mul]
    have em : m p = (Q.right (π k)).toFun (m (t i s)) :=
      (congrArg m hk).trans (equiv _ _)
    have el : (Q.chart i (m p)).2 = a i s * π (P.chart i p).2 := by
      rw [ek, em]
      exact Q.right_label i _ (hq i s hp) _
    have hm : m p ∈ (Q.chart i).source := by
      apply (Q.chart i).mem_source.2
      rw [over]
      exact hp.2
    have ec : Q.chart i (m p) = (s, a i s * π (P.chart i p).2) :=
      Prod.ext ((principalFst Q i _ hm).trans (over p)) el
    unfold quotientPiece
    rw [principalFst P i p ((P.chart i).mem_source.2 hp.1)]
    change (Q.chart i).toOpenPartialHomeomorph.symm
      (s, a i s * π (P.chart i p).2) = m p
    rw [← ec]
    exact (Q.chart i).toOpenPartialHomeomorph.left_inv hm

/-- A holomorphic quotient presentation of H = G/N and Q = P/N.
    The subgroup N is specified by its action kernel. The slices are
    local sections of the holomorphic group quotient. The gluing condition
    identifies the local quotient maps on overlapping trivializations.
    The corresponding total-space map and its orbit fibers are proved below. -/
structure EffectiveQuotient (P : PrincipalGeometry R B G)
    (Q : PrincipalGeometry T B H) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] [MulAction H.carrier Y.carrier] where
  pi : G.carrier →* H.carrier
  piHol : MDifferentiable (MI G) (MI H) pi
  kernel : ∀ k : G.carrier, pi k = 1 ↔ ∀ y : Y.carrier, k • y = y
  slices : ∀ h : H.carrier, ∃ l : H.carrier → G.carrier,
    ∀ᶠ k in 𝓝 h, ContMDiffAt (MI H) (MI G) ⊤ l k ∧ pi (l k) = k
  descends : ∀ (k : G.carrier) (y : Y.carrier), pi k • y = k • y
  offset : B.carrier → B.carrier → H.carrier
  offsetHol : ∀ i, GroupHol B H (common P Q i) (offset i)
  glue : ∀ (i j : B.carrier) (p : R.carrier),
    P.projection.toFun p ∈ common P Q i →
    P.projection.toFun p ∈ common P Q j →
    quotientPiece P Q pi offset i p = quotientPiece P Q pi offset j p

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
  [MulAction H.carrier Y.carrier]
  {P : PrincipalGeometry R B G} {Q : PrincipalGeometry T B H}

namespace EffectiveQuotient

variable (E : EffectiveQuotient P Q Y)

def q (p : R.carrier) : T.carrier :=
  quotientPiece P Q E.pi E.offset (P.projection.toFun p) p

private theorem q_local (i : B.carrier) (p : R.carrier)
    (hp : P.projection.toFun p ∈ common P Q i) :
    E.q p = quotientPiece P Q E.pi E.offset i p :=
  E.glue (P.projection.toFun p) i p (commonCenter P Q _) hp

private theorem q_value (i : B.carrier) (p : R.carrier)
    (hp : P.projection.toFun p ∈ common P Q i) :
    E.q p = (Q.chart i).toOpenPartialHomeomorph.symm
      (P.projection.toFun p, E.offset i (P.projection.toFun p) * E.pi (P.chart i p).2) := by
  rw [E.q_local i p hp]
  unfold quotientPiece
  rw [principalFst P i p ((P.chart i).mem_source.2 hp.1)]

theorem over (p : R.carrier) : Q.projection.toFun (E.q p) = P.projection.toFun p := by
  rw [E.q_value (P.projection.toFun p) p (commonCenter P Q _)]
  exact (Q.chart (P.projection.toFun p)).proj_symm_apply' (Q.covers _)

private theorem label (i : B.carrier) (p : R.carrier)
    (hp : P.projection.toFun p ∈ common P Q i) :
    (Q.chart i (E.q p)).2 = E.offset i (P.projection.toFun p) * E.pi (P.chart i p).2 := by
  have e : Q.chart i (E.q p) =
      (P.projection.toFun p, E.offset i (P.projection.toFun p) * E.pi (P.chart i p).2) := by
    rw [E.q_value i p hp]
    exact (Q.chart i).apply_symm_apply' hp.2
  exact congrArg Prod.snd e

/-- The glued projection is holomorphic on the original total space.
    Locally it is the composition of the principal chart, the group
    quotient and multiplication, and the inverse quotient chart. -/
theorem qHol : MDifferentiable (MI R) (MI T) E.q := by
  intro p
  let b := P.projection.toFun p
  have hp : p ∈ (P.chart b).source := (P.chart b).mem_source.2 (P.covers b)
  have hu : (P.chart b p).1 ∈ common P Q b := by
    rw [principalFst P b p hp]
    exact commonCenter P Q b
  have dc := P.forward b p hp
  have ds : MDifferentiableAt (MI R) (MI B)
      (fun z : R.carrier => (P.chart b z).1) p :=
    (prodFirst B G (P.chart b p)).comp p dc
  have dk : MDifferentiableAt (MI R) (MI G)
      (fun z : R.carrier => (P.chart b z).2) p :=
    (prodSecond B G (P.chart b p)).comp p dc
  have da := (E.offsetHol b (P.chart b p).1 hu).comp p ds
  have dg := (E.piHol (P.chart b p).2).comp p dk
  have dm := (Q.mul_hol (E.offset b (P.chart b p).1, E.pi (P.chart b p).2)).comp p
    (da.prodMk dg)
  have hm : ((P.chart b p).1, E.offset b (P.chart b p).1 * E.pi (P.chart b p).2) ∈
      (Q.chart b).target := (Q.chart b).mem_target.2 hu.2
  have d : MDifferentiableAt (MI R) (MI T)
      (quotientPiece P Q E.pi E.offset b) p :=
    (Q.inverse b _ hm).comp p (ds.prodMk dm)
  have ts : Tendsto (fun z : R.carrier => (P.chart b z).1) (𝓝 p)
      (𝓝 (P.chart b p).1) := ds.continuousAt
  have hv : ∀ᶠ s in 𝓝 (P.chart b p).1, s ∈ common P Q b :=
    (commonOpen P Q b).mem_nhds hu
  have he : E.q =ᶠ[𝓝 p] quotientPiece P Q E.pi E.offset b := by
    filter_upwards [(P.chart b).open_source.mem_nhds hp, ts.eventually hv] with z hz hd
    apply E.q_local b z
    rw [← principalFst P b z hz]
    exact hd
  exact d.congr_of_eventuallyEq he

theorem piOnto : Function.Surjective E.pi := by
  intro h
  obtain ⟨l, hl⟩ := E.slices h
  exact ⟨l h, (hl.self_of_nhds).2⟩

private theorem preimageInChart (i s : B.carrier) (hs : s ∈ common P Q i)
    (z : T.carrier) (hz : Q.projection.toFun z = s) (k : G.carrier)
    (hk : E.pi k = (E.offset i s)⁻¹ * (Q.chart i z).2) :
    E.q ((P.chart i).toOpenPartialHomeomorph.symm (s, k)) = z := by
  let p := (P.chart i).toOpenPartialHomeomorph.symm (s, k)
  have hp : P.projection.toFun p = s := (P.chart i).proj_symm_apply' hs.1
  have hc : P.chart i p = (s, k) := (P.chart i).apply_symm_apply' hs.1
  have hm : P.projection.toFun p ∈ common P Q i := by rw [hp]; exact hs
  have e := E.q_value i p hm
  rw [hp, hc] at e
  change E.q p = (Q.chart i).toOpenPartialHomeomorph.symm
    (s, E.offset i s * E.pi k) at e
  rw [hk, ← mul_assoc, mul_inv_cancel, one_mul] at e
  have hq : z ∈ (Q.chart i).source := by
    apply (Q.chart i).mem_source.2
    rw [hz]
    exact hs.2
  have ec : (s, (Q.chart i z).2) = Q.chart i z :=
    Prod.ext ((principalFst Q i z hq).trans hz).symm rfl
  rw [ec] at e
  exact e.trans ((Q.chart i).toOpenPartialHomeomorph.left_inv hq)

theorem onto : Function.Surjective E.q := by
  intro z
  let b := Q.projection.toFun z
  obtain ⟨k, hk⟩ := E.piOnto ((E.offset b b)⁻¹ * (Q.chart b z).2)
  exact ⟨(P.chart b).toOpenPartialHomeomorph.symm (b, k),
    E.preimageInChart b b (commonCenter P Q b) z rfl k hk⟩

theorem equivariant (p : R.carrier) (k : G.carrier) :
    E.q ((P.right k).toFun p) = (Q.right (E.pi k)).toFun (E.q p) := by
  let b := P.projection.toFun p
  have hp : P.projection.toFun p ∈ common P Q b := commonCenter P Q b
  have hz : P.projection.toFun ((P.right k).toFun p) ∈ common P Q b := by
    rw [P.right_over]
    exact hp
  have hq : E.q p ∈ (Q.chart b).source := by
    apply (Q.chart b).mem_source.2
    rw [E.over]
    exact hp.2
  have hx : E.q ((P.right k).toFun p) ∈ (Q.chart b).source := by
    apply (Q.chart b).mem_source.2
    rw [E.over]
    exact hz.2
  have hy : (Q.right (E.pi k)).toFun (E.q p) ∈ (Q.chart b).source := by
    apply (Q.chart b).mem_source.2
    rw [Q.right_over]
    exact (Q.chart b).mem_source.1 hq
  apply (Q.chart b).toOpenPartialHomeomorph.injOn hx hy
  change Q.chart b (E.q ((P.right k).toFun p)) =
    Q.chart b ((Q.right (E.pi k)).toFun (E.q p))
  apply Prod.ext
  · rw [principalFst Q b _ hx, principalFst Q b _ hy, Q.right_over]
    simp only [E.over, P.right_over]
  · rw [Q.right_label b _ hq _, E.label b _ hz, E.label b p hp,
      P.right_over, P.right_label b p ((P.chart b).mem_source.2 hp.1) k,
      map_mul, mul_assoc]

/-- The fibers are exactly the orbits of the action kernel N. -/
theorem orbit_eq (p z : R.carrier) : E.q p = E.q z ↔
    ∃ k : G.carrier, (∀ y : Y.carrier, k • y = y) ∧ z = (P.right k).toFun p := by
  constructor
  · intro h
    have hb : P.projection.toFun p = P.projection.toFun z :=
      (E.over p).symm.trans ((congrArg Q.projection.toFun h).trans (E.over z))
    obtain ⟨k, hk⟩ := sameBase P p z hb
    refine ⟨k, (E.kernel k).mp ?_, hk⟩
    have he : (Q.right (E.pi k)).toFun (E.q p) = E.q p :=
      (E.equivariant p k).symm.trans ((congrArg E.q hk.symm).trans h.symm)
    let b := Q.projection.toFun (E.q p)
    have hs : E.q p ∈ (Q.chart b).source := (Q.chart b).mem_source.2 (Q.covers b)
    have hl := Q.right_label b (E.q p) hs (E.pi k)
    rw [he] at hl
    exact mul_left_cancel (hl.symm.trans (mul_one _).symm)
  · rintro ⟨k, hk, rfl⟩
    let b := P.projection.toFun p
    have hp : P.projection.toFun p ∈ common P Q b := commonCenter P Q b
    have hz : P.projection.toFun ((P.right k).toFun p) ∈ common P Q b := by
      rw [P.right_over]
      exact hp
    rw [E.q_value b p hp, E.q_value b _ hz, P.right_over,
      P.right_label b p ((P.chart b).mem_source.2 hp.1) k,
      map_mul, (E.kernel k).mpr hk, mul_one]

/-- Lift a holomorphic quotient section near any point. In the common
    chart the group coordinate to lift is aᵢ⁻¹ times its Q coordinate. -/
theorem liftSection (V : Set B.carrier) (ho : IsOpen V)
    (t : B.carrier → T.carrier) (ht : SectionOn Q V t)
    (b : B.carrier) (hb : b ∈ V) :
    ∃ W : Set B.carrier, IsOpen W ∧ b ∈ W ∧ W ⊆ V ∧
      ∃ u : B.carrier → R.carrier, SectionOn P W u ∧
        ∀ z ∈ W, E.q (u z) = t z := by
  let f : B.carrier → H.carrier := fun z =>
    (E.offset b z)⁻¹ * (Q.chart b (t z)).2
  have df (z : B.carrier) (hz : z ∈ V) (hc : z ∈ common P Q b) :
      MDifferentiableAt (MI B) (MI H) f z := by
    have hm : t z ∈ (Q.chart b).source := by
      apply (Q.chart b).mem_source.2
      rw [(ht z hz).1]
      exact hc.2
    have dr := (prodSecond B H (Q.chart b (t z))).comp z
      ((Q.forward b (t z) hm).comp z (ht z hz).2)
    have dl := (Q.inv_hol (E.offset b z)).comp z (E.offsetHol b z hc)
    exact (Q.mul_hol ((E.offset b z)⁻¹, (Q.chart b (t z)).2)).comp z (dl.prodMk dr)
  obtain ⟨l, hl⟩ := E.slices (f b)
  have tf : Tendsto f (𝓝 b) (𝓝 (f b)) :=
    (df b hb (commonCenter P Q b)).continuousAt
  let good : Set B.carrier := {z | z ∈ V ∧ z ∈ common P Q b ∧
    ContMDiffAt (MI H) (MI G) ⊤ l (f z) ∧ E.pi (l (f z)) = f z}
  have hg : good ∈ 𝓝 b := by
    filter_upwards [ho.mem_nhds hb, (commonOpen P Q b).mem_nhds (commonCenter P Q b),
      tf.eventually hl] with z hz hc he
    exact ⟨hz, hc, he⟩
  obtain ⟨W, hw, ow, bw⟩ := mem_nhds_iff.mp hg
  let u : B.carrier → R.carrier := fun z =>
    (P.chart b).toOpenPartialHomeomorph.symm (z, l (f z))
  refine ⟨W, ow, bw, fun _ hz => (hw hz).1, u, ?_, ?_⟩
  · intro z hz
    obtain ⟨hv, hc, dl, _⟩ := hw hz
    have d := (dl.mdifferentiableAt (by simp)).comp z (df z hv hc)
    have hi : MDifferentiableAt (MI B) (MI B) (id : B.carrier → B.carrier) z :=
      mdifferentiableAt_id
    have hm : (z, l (f z)) ∈ (P.chart b).target := (P.chart b).mem_target.2 hc.1
    exact ⟨(P.chart b).proj_symm_apply' hc.1,
      (P.inverse b _ hm).comp z (hi.prodMk d)⟩
  · intro z hz
    obtain ⟨hv, hc, _, he⟩ := hw hz
    exact E.preimageInChart b z hc (t z) (ht z hv).1 (l (f z)) he

end EffectiveQuotient

/-- The action induced on the effective quotient is holomorphic. Locally
    its expression is obtained by composing the original action with a
    holomorphic section of the group quotient. -/
theorem EffectiveQuotient.quotientAction (E : EffectiveQuotient P Q Y)
    (A : HolomorphicAction G Y) : HolomorphicAction H Y := by
  intro p
  obtain ⟨l, hl⟩ := E.slices p.2
  have dl := (hl.self_of_nhds).1
  have df : ContMDiffAt ((MI Y).prod (MI H)) (MI Y) ⊤
      (fun z : Y.carrier × H.carrier => z.1) p := contMDiff_fst p
  have ds : ContMDiffAt ((MI Y).prod (MI H)) (MI H) ⊤
      (fun z : Y.carrier × H.carrier => z.2) p := contMDiff_snd p
  have dp : ContMDiffAt ((MI Y).prod (MI H)) ((MI Y).prod (MI G)) ⊤
      (fun z : Y.carrier × H.carrier => (z.1, l z.2)) p :=
    df.prodMk (dl.comp p ds)
  have da := (A (p.1, l p.2)).comp p (dp.of_le le_top)
  have ts : Tendsto (fun z : Y.carrier × H.carrier => z.2) (𝓝 p) (𝓝 p.2) :=
    ds.continuousAt
  have he : act H Y =ᶠ[𝓝 p]
      (act G Y ∘ (fun z : Y.carrier × H.carrier => (z.1, l z.2))) := by
    filter_upwards [ts.eventually hl] with z hz
    change z.2 • z.1 = l z.2 • z.1
    exact (congrArg (fun k : H.carrier => k • z.1) hz.2.symm).trans
      (E.descends (l z.2) z.1)
  exact da.congr_of_eventuallyEq he

private def representative (E : EffectiveQuotient P Q Y) (p : T.carrier) : R.carrier :=
  Classical.choose (E.onto p)

private theorem representative_spec (E : EffectiveQuotient P Q Y) (p : T.carrier) :
    E.q (representative E p) = p := Classical.choose_spec (E.onto p)

private theorem sameFiber (E : EffectiveQuotient P Q Y) {p z : R.carrier}
    (h : E.q p = E.q z) (y : Y.carrier) :
    bundleQ P Y (p, y) = bundleQ P Y (z, y) := by
  obtain ⟨k, hk, hz⟩ := (E.orbit_eq p z).mp h
  exact Quot.sound (show balanced P Y (p, y) (z, y) from
    ⟨k, hz, (hk y).symm⟩)

private def toEffective (E : EffectiveQuotient P Q Y) : Associated P Y → Associated Q Y := by
  refine Quot.lift (fun p : R.carrier × Y.carrier => bundleQ Q Y (E.q p.1, p.2)) ?_
  intro p z h
  obtain ⟨k, hk, hy⟩ := h
  exact Quot.sound (show balanced Q Y (E.q p.1, p.2) (E.q z.1, z.2) from
    ⟨E.pi k, (congrArg E.q hk).trans (E.equivariant p.1 k),
      hy.trans (E.descends k z.2).symm⟩)

private def fromEffective (E : EffectiveQuotient P Q Y) : Associated Q Y → Associated P Y := by
  refine Quot.lift
    (fun p : T.carrier × Y.carrier => bundleQ P Y (representative E p.1, p.2)) ?_
  intro p z h
  obtain ⟨k, hk, hy⟩ := h
  obtain ⟨g, rfl⟩ := E.piOnto k
  have eq : E.q ((P.right g).toFun (representative E p.1)) =
      E.q (representative E z.1) := by
    rw [E.equivariant, representative_spec E p.1, representative_spec E z.1, hk]
  have e : bundleQ P Y (representative E p.1, p.2) =
      bundleQ P Y ((P.right g).toFun (representative E p.1), z.2) :=
    Quot.sound (show balanced P Y (representative E p.1, p.2)
      ((P.right g).toFun (representative E p.1), z.2) from
        ⟨g, rfl, hy.trans (E.descends g z.2)⟩)
  exact e.trans (sameFiber E eq z.2)

/-- The canonical identification [q(p),y] ↦ [p,y]. -/
def identify (E : EffectiveQuotient P Q Y) : Associated Q Y ≃ Associated P Y where
  toFun := fromEffective E
  invFun := toEffective E
  left_inv := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨p, y⟩
    change bundleQ Q Y (E.q (representative E p), y) = bundleQ Q Y (p, y)
    rw [representative_spec]
  right_inv := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨p, y⟩
    change bundleQ P Y (representative E (E.q p), y) = bundleQ P Y (p, y)
    exact sameFiber E (representative_spec E (E.q p)) y

theorem identify_q (E : EffectiveQuotient P Q Y) (p : R.carrier) (y : Y.carrier) :
    identify E (bundleQ Q Y (E.q p, y)) = bundleQ P Y (p, y) :=
  sameFiber E (representative_spec E (E.q p)) y

private theorem identify_base (E : EffectiveQuotient P Q Y) (x : Associated Q Y) :
    baseOf P Y (identify E x) = baseOf Q Y x := by
  refine Quot.inductionOn x ?_
  rintro ⟨p, y⟩
  change P.projection.toFun (representative E p) = Q.projection.toFun p
  rw [← E.over, representative_spec]

def identifyAbove (E : EffectiveQuotient P Q Y) (W : Set B.carrier) :
    Above Q Y W ≃ Above P Y W where
  toFun x := ⟨identify E x.val, by rw [identify_base]; exact x.property⟩
  invFun x := ⟨(identify E).symm x.val, by
    rw [← identify_base E ((identify E).symm x.val), Equiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((identify E).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((identify E).apply_symm_apply x.val)

/-- Equality of the transported effective atlas and the original atlas.
    For a Q frame we locally lift the section holomorphically to P.
    Conversely a P frame t projects to the holomorphic frame q ∘ t.
    In both directions the fiber variable stays unchanged. -/
theorem sameAtlas (E : EffectiveQuotient P Q Y) :
    LocalParams Q Y (identify E) = LocalParams P Y id := by
  funext W f
  apply propext
  constructor
  · intro h s
    obtain ⟨V, ho, hs, t, ht, he⟩ := h s
    obtain ⟨L, ol, sl, i, u, hu, eu⟩ := E.liftSection V ho t ht s.val hs
    refine ⟨L, ol, sl, u, hu, ?_⟩
    intro r hr y
    calc
      f r y = identify E (bundleQ Q Y (t r.val, y)) := he r (i hr) y
      _ = identify E (bundleQ Q Y (E.q (u r.val), y)) := by rw [eu r.val hr]
      _ = bundleQ P Y (u r.val, y) := identify_q E _ _
  · intro h s
    obtain ⟨V, ho, hs, t, ht, he⟩ := h s
    refine ⟨V, ho, hs, fun z => E.q (t z), ?_, ?_⟩
    · intro z hz
      exact ⟨(E.over (t z)).trans (ht z hz).1,
        (E.qHol (t z)).comp z (ht z hz).2⟩
    · intro r hr y
      exact (he r hr y).trans (identify_q E (t r.val) y).symm

private theorem sectionInOriginal (E : EffectiveQuotient P Q Y)
    {W : Set B.carrier} (ho : IsOpen W) (σ : W → T.carrier)
    (hσ : SectionHol Q W σ) :
    LocalParams P Y id W (fun s y => identify E (bundleQ Q Y (σ s, y))) := by
  rw [← sameAtlas E]
  exact sectionParams Q Y (identify E) ho σ hσ

/-- The product equivalence over f⁻¹(W) induced by a Q section. -/
def originalEquiv (E : EffectiveQuotient P Q Y) {W : Set B.carrier}
    (ho : IsOpen W) (σ : W → T.carrier) (hσ : SectionHol Q W σ) :
    (W × Y.carrier) ≃ Above P Y W :=
  frameEquiv P Y (fun s y => identify E (bundleQ Q Y (σ s, y)))
    (sectionInOriginal E ho σ hσ)

/-- In matching holomorphic product charts both coordinate maps of the
    identification are the identity. -/
theorem matchingCoordinates (E : EffectiveQuotient P Q Y) {W : Set B.carrier}
    (ho : IsOpen W) (σ : W → T.carrier) (hσ : SectionHol Q W σ)
    (z : W × Y.carrier) :
    (originalEquiv E ho σ hσ).symm
      (identifyAbove E W (sectionEquiv Q Y ho σ hσ z)) = z ∧
    (sectionEquiv Q Y ho σ hσ).symm
      ((identifyAbove E W).symm (originalEquiv E ho σ hσ z)) = z := by
  have h : identifyAbove E W (sectionEquiv Q Y ho σ hσ z) =
      originalEquiv E ho σ hσ z := rfl
  constructor
  · rw [h, Equiv.symm_apply_apply]
  · rw [← h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The infinitesimal-action sheaf isomorphism in section frames.
    The local adjoint bundle is trivialized by σ. The target consists of
    holomorphic vertical fields on the original inverse image f⁻¹(W).
    The map is the orbit differential transported by the product
    equivalence. Its pointwise expression commutes with restriction. -/
def TauIso (E : EffectiveQuotient P Q Y) : Prop :=
  ∀ (W : Set B.carrier) (ho : IsOpen W) (σ : W → T.carrier)
    (hσ : SectionHol Q W σ),
    ∃ good : TauHol B H Y W,
      Function.Bijective (fun a : LieSections B H W =>
        (verticalCoordinates P Y (originalEquiv E ho σ hσ)).symm
          (tauOn B H Y W good a))

private theorem inCoordinates (E : EffectiveQuotient P Q Y) (h : TauIso E) :
    TauInCharts Q Y := by
  intro W ho σ hσ
  obtain ⟨good, bij⟩ := h W ho σ hσ
  let e := verticalCoordinates P Y (originalEquiv E ho σ hσ)
  refine ⟨good, ?_⟩
  constructor
  · intro a b hab
    exact bij.1 (congrArg e.symm hab)
  · intro Z
    obtain ⟨a, ha⟩ := bij.2 (e.symm Z)
    exact ⟨a, e.symm.injective ha⟩

section Recovery

variable (E : EffectiveQuotient P Q Y) {U : Set B.carrier}

/-- Every effective section chart is a chart of the original bundle.
    This uses the proved equality of holomorphic atlases. -/
def bundleChartOf (c : SectionChart Q U) : ProductChart P Y U where
  dom := c.dom
  openDom := c.openDom
  inside := c.inside
  point := fun s y => identify E (bundleQ Q Y (c.sigma s, y))
  valid := sectionInOriginal E c.openDom c.sigma c.hol

def chartLift (D : Splitting P Y U) (c : SectionChart Q U) (s : c.dom)
    (y : Y.carrier) : LiftMap B Y :=
  inChart D (bundleChartOf E c) s y

def Recovers (D : Splitting P Y U) (c : SectionChart Q U)
    (a : c.dom → TLin B H) : Prop :=
  OneFormHol B H c.dom a ∧
    ∀ (s : c.dom) (y : Y.carrier) (v : B.model),
      chartLift E D c s y v = (v, -(rho H Y y (a s v)))

private theorem coordinatesChange (A : HolomorphicAction H Y)
    (D : Splitting P Y U) (c d : SectionChart Q U)
    (i : d.dom ⊆ c.dom) (k : B.carrier → H.carrier) (hk : GroupHol B H d.dom k)
    (rel : ∀ s : d.dom, d.sigma s =
      (Q.right (k s.val)).toFun (c.sigma ⟨s.val, i s.property⟩))
    (s : d.dom) (y : Y.carrier) (v : B.model) :
    td ((MI B).prod (MI Y)) ((MI B).prod (MI Y)) (changeMap B H Y k)
        (s.val, y) (chartLift E D d s y v) =
      chartLift E D c ⟨s.val, i s.property⟩ (k s.val • y) v := by
  let r : c.dom := ⟨s.val, i s.property⟩
  have pointEq (z : d.dom) (w : Y.carrier) :
      (bundleChartOf E c).point ⟨z.val, i z.property⟩ (k z.val • w) =
        (bundleChartOf E d).point z w := by
    exact congrArg (identify E) (Quot.sound
      (show balanced Q Y (c.sigma ⟨z.val, i z.property⟩, k z.val • w)
        (d.sigma z, w) from ⟨k z.val, rel z, rfl⟩))
  have diff (z : d.dom) (w : Y.carrier) :
      MDifferentiableAt ((MI B).prod (MI Y)) ((MI B).prod (MI Y))
        (changeMap B H Y k) (z.val, w) := by
    have hf := prodFirst B Y (z.val, w)
    have hs := prodSecond B Y (z.val, w)
    have ha : MDifferentiableAt ((MI Y).prod (MI H)) (MI Y)
        (act H Y) (w, k z.val) := (A (w, k z.val)).mdifferentiableAt (by simp)
    exact hf.prodMk (ha.comp (z.val, w)
      (hs.prodMk ((hk z.val z.property).comp (z.val, w) hf)))
  have hx : chartPoint (bundleChartOf E c) r (k s.val • y) =
      chartPoint (bundleChartOf E d) s y := Subtype.ext (pointEq s y)
  have he := (D (chartPoint (bundleChartOf E d) s y)).tangent v
    (bundleChartOf E c) (bundleChartOf E d) d.dom d.openDom i (fun _ h => h)
    (changeMap B H Y k) (fun z w => ⟨diff z w, rfl, pointEq z w⟩) s y hx rfl
  exact he.trans (congrArg (fun L : LiftMap B Y => L v)
    (value_eq D (bundleChartOf E c) r (k s.val • y) hx))

/-- Evaluate D₀ − D on one coordinate vector field. Its vertical
    component equals the vertical component of D evaluated at −v.
    Surjectivity of the infinitesimal action supplies the inverse section. -/
private theorem inverseOnPatch (hτ : TauInCharts Q Y) (D : Splitting P Y U)
    (hD : SplittingHol D) (c : SectionChart Q U) (b : B.carrier) (v : B.model) :
    ∃ a : LieSections B H (patch B c.dom b),
      ∀ (s : patch B c.dom b) (y : Y.carrier),
        rho H Y y (a.val s) =
          -((chartLift E D c (unpatch B c.dom b s) y (jac B s.val b s.val v)).2) := by
  have ho : IsOpen (patch B c.dom b) :=
    c.openDom.inter (chartAt B.model b).open_source
  have i : patch B c.dom b ⊆ c.dom := by
    intro s hs
    exact hs.1
  obtain ⟨good, bij⟩ := hτ (patch B c.dom b) ho _
    (restrictSection Q i c.hol)
  let Z : VerticalSections B Y (patch B c.dom b) :=
    ⟨fun s y => (chartLift E D c (unpatch B c.dom b s) y
      (jac B s.val b s.val (-v))).2, hD (bundleChartOf E c) b (-v)⟩
  obtain ⟨a, ha⟩ := bij.2 Z
  refine ⟨a, ?_⟩
  intro s y
  have he := congrArg
    (fun F : VerticalSections B Y (patch B c.dom b) => F.val s y) ha
  change rho H Y y (a.val s) =
    (chartLift E D c (unpatch B c.dom b s) y (jac B s.val b s.val (-v))).2 at he
  rw [map_neg, map_neg] at he
  exact he

private theorem inverseAt (hτ : TauInCharts Q Y) (D : Splitting P Y U)
    (hD : SplittingHol D) (c : SectionChart Q U) (s : c.dom) (v : B.model) :
    ∃ x : H.model, ∀ y : Y.carrier,
      rho H Y y x = -((chartLift E D c s y v).2) := by
  obtain ⟨a, ha⟩ := inverseOnPatch E hτ D hD c s.val v
  let t : patch B c.dom s.val :=
    ⟨s.val, ⟨s.property, mem_chart_source B.model s.val⟩⟩
  refine ⟨a.val t, ?_⟩
  intro y
  have he := ha t y
  change rho H Y y (a.val t) =
    -((chartLift E D c s y (jac B s.val s.val s.val v)).2) at he
  rw [jac_center] at he
  exact he

/-- Injectivity makes the inverse evaluations additive and complex-linear.
    The base has finite complex dimension n as in the paper. -/
private theorem inverseLinear [FiniteDimensional ℂ B.model]
    (hτ : TauInCharts Q Y) (D : Splitting P Y U) (hD : SplittingHol D)
    (c : SectionChart Q U) (s : c.dom) :
    ∃ A : TLin B H, ∀ (v : B.model) (y : Y.carrier),
      rho H Y y (A v) = -((chartLift E D c s y v).2) := by
  let f : B.model → H.model := fun v => Classical.choose (inverseAt E hτ D hD c s v)
  have hf (v : B.model) (y : Y.carrier) :
      rho H Y y (f v) = -((chartLift E D c s y v).2) :=
    Classical.choose_spec (inverseAt E hτ D hD c s v) y
  let L : B.model →ₗ[ℂ] H.model :=
    { toFun := f
      map_add' := by
        intro v w
        apply separates hτ c s
        intro y
        rw [hf (v + w) y, map_add (rho H Y y), hf v y, hf w y,
          map_add (chartLift E D c s y)]
        change -((chartLift E D c s y v).2 + (chartLift E D c s y w).2) =
          -((chartLift E D c s y v).2) + -((chartLift E D c s y w).2)
        rw [neg_add]
      map_smul' := by
        intro r v
        change f (r • v) = r • f v
        apply separates hτ c s
        intro y
        rw [hf (r • v) y, map_smul (rho H Y y), hf v y,
          map_smul (chartLift E D c s y)]
        change -(r • (chartLift E D c s y v).2) = r • (-((chartLift E D c s y v).2))
        rw [smul_neg] }
  let A : TLin B H := ⟨L, L.continuous_of_finiteDimensional⟩
  exact ⟨A, hf⟩

/-- The inverse sections agree with the assembled linear maps on every
    coordinate frame. This proves holomorphicity and uniqueness. -/
private theorem inFrame [FiniteDimensional ℂ B.model]
    (hτ : TauInCharts Q Y) (D : Splitting P Y U) (hD : SplittingHol D)
    (c : SectionChart Q U) :
    ∃! a : c.dom → TLin B H, Recovers E D c a := by
  let a : c.dom → TLin B H := fun s =>
    Classical.choose (inverseLinear E hτ D hD c s)
  have ha (s : c.dom) (v : B.model) (y : Y.carrier) :
      rho H Y y (a s v) = -((chartLift E D c s y v).2) :=
    Classical.choose_spec (inverseLinear E hτ D hD c s) v y
  have hol : OneFormHol B H c.dom a := by
    intro b v
    obtain ⟨f, hf⟩ := inverseOnPatch E hτ D hD c b v
    have e : (fun t : patch B c.dom b =>
        a (unpatch B c.dom b t) (jac B t.val b t.val v)) = f.val := by
      funext t
      apply separates hτ c (unpatch B c.dom b t)
      intro y
      exact (ha (unpatch B c.dom b t) (jac B t.val b t.val v) y).trans (hf t y).symm
    rw [e]
    exact f.property
  refine ⟨a, ⟨hol, ?_⟩, ?_⟩
  · intro s y v
    apply Prod.ext
    · exact (D (chartPoint (bundleChartOf E c) s y)).splits
        (bundleChartOf E c) s y rfl v
    · change (chartLift E D c s y v).2 = -(rho H Y y (a s v))
      rw [ha s v y, neg_neg]
  · intro b hb
    funext s
    apply ContinuousLinearMap.ext
    intro v
    apply separates hτ c s
    intro y
    have e := congrArg Prod.snd (hb.2 s y v)
    change (chartLift E D c s y v).2 = -(rho H Y y (b s v)) at e
    rw [ha s v y, e, neg_neg]

/-- The associated lift chart-change identity computes the discrepancy
    of the graphs. It vanishes because both represent the same tangent
    lift on P ×_G Y. The inverse adjoint converts the right logarithmic
    derivative into the left logarithmic derivative. -/
private theorem gaugeLaw (A : HolomorphicAction H Y) (hτ : TauInCharts Q Y)
    (D : Splitting P Y U) (c d : SectionChart Q U) (i : d.dom ⊆ c.dom)
    (k : B.carrier → H.carrier) (hk : GroupHol B H d.dom k)
    (rel : ∀ s : d.dom, d.sigma s =
      (Q.right (k s.val)).toFun (c.sigma ⟨s.val, i s.property⟩))
    (a : c.dom → TLin B H) (b : d.dom → TLin B H)
    (ha : Recovers E D c a) (hb : Recovers E D d b)
    (s : d.dom) (v : B.model) :
    b s v = adInv H (k s.val) (a ⟨s.val, i s.property⟩ v) +
      modelD H H (fun z => (k s.val)⁻¹ * z) (k s.val) (modelD B H k s.val v) := by
  let r : c.dom := ⟨s.val, i s.property⟩
  have e : a r v + rightLogDerivative (B := B) H k s.val v -
      adInv H (k s.val)⁻¹ (b s v) = 0 := by
    apply separates hτ d s
    intro z
    let y := (k s.val)⁻¹ • z
    have hy : k s.val • y = z := by
      change k s.val • ((k s.val)⁻¹ • z) = z
      rw [← mul_smul, mul_inv_cancel, one_smul]
    have hdv : chartLift E D d s y v =
        AssociatedLiftChartChange.lift B H Y (b s) y v := hb.2 s y v
    have hcv : chartLift E D c r (k s.val • y) v =
        AssociatedLiftChartChange.lift B H Y (a r) (k s.val • y) v :=
      ha.2 r (k s.val • y) v
    have eq : td ((MI B).prod (MI Y)) ((MI B).prod (MI Y))
        (changeMap B H Y k) (s.val, y)
        (AssociatedLiftChartChange.lift B H Y (b s) y v) =
        AssociatedLiftChartChange.lift B H Y (a r) (k s.val • y) v := by
      rw [← hdv, ← hcv]
      exact coordinatesChange E A D c d i k hk rel s y v
    have h := change_formula (X := T) (B := B) (G := H) (Y := Y)
      (P := Q) (A := A) (g := k) (s := s.val) (hg := hk s.val s.property)
      (a := a r) (b := b s) (y := y) (v := v)
    rw [eq, sub_self] at h
    have h0 := congrArg Prod.snd h.symm
    change rho H Y (k s.val • y)
      (a r v + rightLogDerivative (B := B) H k s.val v -
        adInv H (k s.val)⁻¹ (b s v)) = 0 at h0
    rw [hy] at h0
    rw [map_zero]
    exact h0
  have h := congrArg (adInv H (k s.val)) (sub_eq_zero.mp e)
  rw [map_add, undoAd Q, leftLog Q] at h
  exact h.symm

end Recovery

/-- Local recovery for Corollary 3.2. The splitting is quantified on the
    original associated bundle independently of the quotient presentation.
    The first conjunct recovers the unique holomorphic form in σ. The
    second recovers the form in every σg and proves the transition law
    on every tangent vector. Here adInv H h is Ad_{h⁻¹}, and the last
    differential is left translation of dg by h⁻¹. -/
theorem recoverLocalPrincipalForms [FiniteDimensional ℂ B.model]
    (E : EffectiveQuotient P Q Y) (A : HolomorphicAction G Y)
    (hτ : TauIso E) (U : Set B.carrier) (hU : IsOpen U)
    (σ : U → T.carrier) (hσ : SectionHol Q U σ)
    (D : Splitting P Y U) (hD : SplittingHol D) :
    (∃! a : U → TLin B H, Recovers E D (originalChart Q hU σ hσ) a) ∧
    ∀ (V : Set B.carrier) (hV : IsOpen V) (i : V ⊆ U)
      (g : V → H.carrier) (hg : GroupHol B H V (extendGauge B H V g)),
      (∃! b : V → TLin B H, Recovers E D (changedChart Q σ hσ hV i g hg) b) ∧
      ∀ (a : U → TLin B H) (b : V → TLin B H),
        Recovers E D (originalChart Q hU σ hσ) a →
        Recovers E D (changedChart Q σ hσ hV i g hg) b →
        ∀ (s : V) (v : B.model),
          b s v = adInv H (g s) (a ⟨s.val, i s.property⟩ v) +
            modelD H H (fun z => (g s)⁻¹ * z) (g s)
              (modelD B H (extendGauge B H V g) s.val v) := by
  have τ := inCoordinates E hτ
  let c := originalChart Q hU σ hσ
  refine ⟨inFrame E τ D hD c, ?_⟩
  intro V hV i g hg
  let d := changedChart Q σ hσ hV i g hg
  refine ⟨inFrame E τ D hD d, ?_⟩
  intro a b ha hb s v
  have rel : ∀ t : d.dom, d.sigma t =
      (Q.right (extendGauge B H V g t.val)).toFun
        (c.sigma ⟨t.val, i t.property⟩) := by
    intro t
    change (Q.right (g t)).toFun (σ ⟨t.val, i t.property⟩) =
      (Q.right (extendGauge B H V g t.val)).toFun (σ ⟨t.val, i t.property⟩)
    rw [extendGauge_at B H V g t]
  have h := gaugeLaw E (E.quotientAction A) τ D c d i
    (extendGauge B H V g) hg rel a b ha hb s v
  rw [extendGauge_at B H V g s] at h
  exact h

end EffectiveBundle

end NzLean.HolomorphicConnections.QuotientRecovery

end
