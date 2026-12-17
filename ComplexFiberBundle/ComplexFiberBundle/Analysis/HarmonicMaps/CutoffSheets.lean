import ComplexFiberBundle.Analysis.HarmonicMaps.CutoffTensionCoordinates

/-!
Li–Sheng, §5, Proposition 5.27. Sheetwise extension and the coordinate
interpretation of the velocity in isometric translates of the target
chart. The covering atlas is the one used for the integrated variation.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.Cutoff

variable {d n m : ℕ}
  {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {σ : Measure S} [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
  {N : Type*} [TopologicalSpace N] [MeasurableSpace N] {ν : Measure N}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ} {o : Y}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {A : MetricAtlas d σ} {B : MetricAtlas n ν}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (C : SheetCover A Γ U)

def sheet (i : S) (W : Set S) (a : Γ) : Set U :=
  C.proj ⁻¹' W ∩ (fun z => a • C.lift i z) '' (A.c i).target

def EvenChart (i : S) (W : Set S) : Prop :=
  IsOpen W ∧ W ⊆ (A.c i).source ∧
  (∀ a : Γ, IsOpen (sheet C i W a) ∧
    ContinuousOn (fun s => a • C.lift i (A.c i s)) W ∧
    (∀ s ∈ W, C.proj (a • C.lift i (A.c i s)) = s) ∧
    (∀ y ∈ sheet C i W a, a • C.lift i (A.c i (C.proj y)) = y)) ∧
  ∀ y : U, C.proj y ∈ W → ∃! a : Γ, y ∈ sheet C i W a

lemma sheetInverse (i : S) {W : Set S} (a : Γ) {y : U}
    (hy : y ∈ sheet C i W a) : a • C.lift i (A.c i (C.proj y)) = y := by
  obtain ⟨z,hz,rfl⟩ := hy.2
  rw [C.deck,C.inverse i z hz,(A.c i).right_inv hz]

lemma evenlyCovered (i : S) {W : Set S} (hW : IsOpen W)
    (hw : W ⊆ (A.c i).source) : EvenChart C i W := by
  refine ⟨hW,hw,?_,?_⟩
  · intro a
    refine ⟨(hW.preimage C.continuous_proj).inter (C.open_lift i a),?_,?_,?_⟩
    · change ContinuousOn ((fun z => a • C.lift i z) ∘ (A.c i)) W
      exact (C.continuous_lift i a).comp ((A.c i).continuousOn.mono hw)
        (fun _ hs => (A.c i).map_source (hw hs))
    · intro s hs
      rw [C.deck,C.inverse i _ ((A.c i).map_source (hw hs)),(A.c i).left_inv (hw hs)]
    · exact fun _ hy => sheetInverse C i a hy
  · intro y hy
    have hu := C.sheets i y (hw hy)
    obtain ⟨a,ha⟩ := hu.exists
    refine ⟨a,⟨hy, A.c i (C.proj y), (A.c i).map_source (hw hy), ha⟩,?_⟩
    intro b hb
    exact hu.unique (sheetInverse C i b hb) ha

section Extension
variable {Z : Type*} [MulAction Γ Z]

def paste (i : S) {W : Set S} (hw : W ⊆ (A.c i).source)
    (f : U → Z) (v : ℝ → Rn d → Z) (t : ℝ) (y : U) : Z :=
  if h : C.proj y ∈ W then
    (C.sheets i y (hw h)).exists.choose • v t (A.c i (C.proj y))
  else f y

lemma pasteLift (i : S) {W : Set S} (hw : W ⊆ (A.c i).source)
    (f : U → Z) (v : ℝ → Rn d → Z) (t : ℝ) (a : Γ) (z : Rn d)
    (hz : z ∈ (A.c i).target) (hW : (A.c i).symm z ∈ W) :
    paste C i hw f v t (a • C.lift i z) = a • v t z := by
  have e : C.proj (a • C.lift i z) = (A.c i).symm z :=
    (C.deck a _).trans (C.inverse i z hz)
  have h : C.proj (a • C.lift i z) ∈ W := e.symm ▸ hW
  let H := C.sheets i (a • C.lift i z) (hw h)
  have ha : H.exists.choose = a := H.unique H.exists.choose_spec (by
    rw [e,(A.c i).right_inv hz])
  rw [paste,dif_pos h]
  change H.exists.choose • v t (A.c i (C.proj (a • C.lift i z))) = _
  rw [ha,e,(A.c i).right_inv hz]

theorem equivariantPaste (i : S) {W : Set S} (hw : W ⊆ (A.c i).source)
    (f : U → Z) (v : ℝ → Rn d → Z)
    (hf : ∀ a : Γ, ∀ y, f (a • y) = a • f y) (t : ℝ) (a : Γ) (y : U) :
    paste C i hw f v t (a • y) = a • paste C i hw f v t y := by
  by_cases hy : C.proj y ∈ W
  · obtain ⟨b,hb⟩ := (C.sheets i y (hw hy)).exists
    let z := A.c i (C.proj y)
    have hz : z ∈ (A.c i).target := (A.c i).map_source (hw hy)
    have hs : (A.c i).symm z ∈ W := by
      dsimp [z]
      rwa [(A.c i).left_inv (hw hy)]
    have hb' : b • C.lift i z = y := hb
    calc
      _ = paste C i hw f v t ((a * b) • C.lift i z) := by rw [mul_smul,hb']
      _ = (a * b) • v t z := pasteLift C i hw f v t _ z hz hs
      _ = a • paste C i hw f v t (b • C.lift i z) := by
        rw [pasteLift C i hw f v t b z hz hs,mul_smul]
      _ = _ := by rw [hb']
  · have he : C.proj (a • y) ∉ W := by rwa [C.deck]
    rw [paste,dif_neg he,paste,dif_neg hy,hf]

lemma pasteFixed (i : S) {W : Set S} (hw : W ⊆ (A.c i).source)
    (f : U → Z) (v : ℝ → Rn d → Z)
    (hf : ∀ a : Γ, ∀ y, f (a • y) = a • f y) (t : ℝ) (y : U)
    (h : C.proj y ∈ W → v t (A.c i (C.proj y)) = f (C.lift i (A.c i (C.proj y)))) :
    paste C i hw f v t y = f y := by
  by_cases hy : C.proj y ∈ W
  · rw [paste,dif_pos hy,h hy,← hf]
    exact congrArg f (C.sheets i y (hw hy)).exists.choose_spec
  · rw [paste,dif_neg hy]
end Extension

/-- Regularity in the specified coordinate chart of N. -/
def Seen (B : MetricAtlas n ν) (p : N) (q : E → N) (x : E) : Prop :=
  (∀ᶠ z in 𝓝 x, q z ∈ (B.c p).source) ∧ ContDiffAt ℝ ∞ ((B.c p) ∘ q) x

def NRegular (B : MetricAtlas n ν) (q : E → N) (x : E) : Prop :=
  ∃ p : N, Seen B p q x

def PRegular (q : E → Pot K o) (x : E) : Prop :=
  FiberSmooth K (fun z => gauge (q z)) x

/-- The Monge–Ampère density in affine coordinates. -/
def densityRatio (q : Pot K o) (y : Y) : ℝ :=
  (Matrix.det (complexHessian (fun z => K.potential y z + leaf y (gauge q) z)
    (chartAt (Cn m) y y))).re / (Matrix.det (referenceMatrix K y)).re

def average (q : Pot K o) (u : Y → ℝ) : ℝ :=
  (μ.real univ)⁻¹ * ∫ y, densityRatio q y * u y ∂μ

/-- The quotient L² pairing uses the zero-mean lifts of the two affine
coordinate velocities. -/
def metricPot (q : Pot K o) (u v : Y → ℝ) : ℝ :=
  average q (fun y => (u y - average q u) * (v y - average q v))

def potD (q : E → Pot K o) (x a : E) (y : Y) : ℝ :=
  dd (fun z => gauge (q z) y) a x

variable [MulAction Γ N] [MulAction Γ (Pot K o)]

/-- Smooth isometric deck actions tested on finite-dimensional plots. -/
def NIsometries (Γ : Type*) [Group Γ] [MulAction Γ N] (B : MetricAtlas n ν) : Prop :=
  ∀ (a : Γ) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (q : D → N) (x : D), NRegular B q x →
    NRegular B (fun z => a • q z) x ∧
    ∀ p r : N, q x ∈ (B.c p).source → a • q x ∈ (B.c r).source →
      ∀ v w : D,
      metricN B r (B.c r (a • q x))
        (fderiv ℝ (fun z => B.c r (a • q z)) x v)
        (fderiv ℝ (fun z => B.c r (a • q z)) x w) =
      metricN B p (B.c p (q x))
        (fderiv ℝ ((B.c p) ∘ q) x v) (fderiv ℝ ((B.c p) ∘ q) x w)

def PIsometries (Γ : Type*) [Group Γ] (K : KahlerData m Y μ) (o : Y)
    [MulAction Γ (Pot K o)] : Prop :=
  ∀ (a : Γ) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (q : D → Pot K o) (x : D), PRegular q x →
    PRegular (fun z => a • q z) x ∧ ∀ v w : D,
      metricPot (a • q x) (potD (fun z => a • q z) x v) (potD (fun z => a • q z) x w) =
      metricPot (q x) (potD q x v) (potD q x w)

def Immersion (B : MetricAtlas n ν) (j : N → Pot K o) : Prop :=
  ∀ p : N, ∀ z ∈ (B.c p).target,
    let q := fun w => j ((B.c p).symm w)
    PRegular q z ∧ Function.Injective (potD q z) ∧
    ∀ v w : Rn n, metricPot (q z) (potD q z v) (potD q z w) = metricN B p z v w

def SmoothLift (B : MetricAtlas n ν) (h : U → N) : Prop :=
  ∀ i : S, ∀ z ∈ (A.c i).target, ∀ p : N,
    h (C.lift i z) ∈ (B.c p).source → Seen B p (fun w => h (C.lift i w)) z

def nView (B : MetricAtlas n ν) (h : U → N) (i : S) (p : N) (z : Rn d) : Rn n :=
  B.c p (h (C.lift i z))

def pView (j : N → Pot K o) (h : U → N) (i : S) (z : Rn d) : Y → ℝ :=
  gauge (j (h (C.lift i z)))

lemma viewSmooth {j : N → Pot K o} {h : U → N} (hj : Immersion B j)
    (hh : SmoothLift C B h) (i : S) (z : Rn d) (hz : z ∈ (A.c i).target)
    (p : N) (hp : h (C.lift i z) ∈ (B.c p).source) :
    ContDiffAt ℝ ∞ (nView C B h i p) z ∧ FiberSmooth K (pView C j h i) z := by
  have hn := hh i z hz p hp
  have hj' := (hj p _ ((B.c p).map_source hp)).1
  have he : pView C j h i =ᶠ[𝓝 z] fun w =>
      gauge (j ((B.c p).symm (nView C B h i p w))) := by
    filter_upwards [hn.1] with w hw
    unfold pView nView
    rw [(B.c p).left_inv hw]
  refine ⟨hn.2,?_⟩
  exact (FiberSmooth.precomp (g := nView C B h i p) hj' hn.2).congr he

/-- A cutoff on the base is expressed by its smooth extension by zero. -/
def BaseCutoff (A : MetricAtlas d σ) (W : Set S) (χ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ χ s) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
  ∀ i : S, ∀ z ∈ (A.c i).target, ContDiffAt ℝ ∞ (χ ∘ (A.c i).symm) z

lemma cutoffZero {χ : S → ℝ} {s : S} (h : s ∉ tsupport χ) : χ s = 0 := by
  by_contra hn
  exact h (subset_closure (show s ∈ Function.support χ from hn))

/-- In the translated sheet aW the target chart is the original chart
composed with the inverse isometry a⁻¹. Its metric coefficients agree with
those in the original chart. Thus the trace in the formula is computed on
the untransformed representative of the map. The test includes genuine
joint smoothness before applying the inverse target isometry. -/
def RealizedAt (B : MetricAtlas n ν) (j : N → Pot K o) (h : U → N)
    (χ : S → ℝ) (ε : ℝ) (F : ℝ → U → N) (G : ℝ → U → Pot K o) (s : S) : Prop :=
  ∃ (i : S) (z : Rn d) (p : N), z ∈ (A.c i).target ∧ (A.c i).symm z = s ∧
    h (C.lift i z) ∈ (B.c p).source ∧ ∀ a : Γ,
    (∀ t : ℝ, |t| < ε →
      NRegular B (fun r : ℝ × Rn d => F r.1 (a • C.lift i r.2)) (t,z) ∧
      PRegular (fun r : ℝ × Rn d => G r.1 (a • C.lift i r.2)) (t,z) ∧
      ∀ᶠ r : ℝ × Rn d in 𝓝 (t,z),
        a⁻¹ • F r.1 (a • C.lift i r.2) ∈ (B.c p).source) ∧
    HasDerivAt (fun t => B.c p (a⁻¹ • F t (a • C.lift i z)))
      (χ s • tensionN A B i p (nView C B h i p) z) 0 ∧
    ∀ y : Y, HasDerivAt (fun t => gauge (a⁻¹ • G t (a • C.lift i z)) y)
      (χ s * tensionPot A K o i (pView C j h i) z y) 0

private lemma lineVelocity (u v : E) :
    HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u)

lemma realizedOfFormula (hY : ComplexCharts m Y) (hN : NIsometries Γ B)
    (hP : PIsometries Γ K o) {j : N → Pot K o} {h : U → N}
    (hj : Immersion B j) (hh : SmoothLift C B h) {χ : S → ℝ} {ε : ℝ}
    (hε : 0 < ε) {F : ℝ → U → N} {G : ℝ → U → Pot K o}
    (hF : ∀ t, ∀ a : Γ, ∀ y, F t (a • y) = a • F t y)
    (hG : ∀ t, ∀ a : Γ, ∀ y, G t (a • y) = a • G t y)
    (i : S) (z : Rn d) (p : N) (hz : z ∈ (A.c i).target)
    (hp : h (C.lift i z) ∈ (B.c p).source)
    (hc : ContDiffAt ℝ ∞ (χ ∘ (A.c i).symm) z)
    (hr : ∀ t : ℝ, |t| < ε → ∀ᶠ r : ℝ × Rn d in 𝓝 (t,z),
      F r.1 (C.lift i r.2) ∈ (B.c p).source ∧
      B.c p (F r.1 (C.lift i r.2)) = moveN A B i p (nView C B h i p) χ r ∧
      gauge (G r.1 (C.lift i r.2)) = movePot A K o i (pView C j h i) χ r) :
    RealizedAt C B j h χ ε F G ((A.c i).symm z) := by
  have hs := viewSmooth C hj hh i z hz p hp
  have hv : positivePot K (pView C j h i z) := (gaugeGood (j (h (C.lift i z)))).2.2
  refine ⟨i,z,p,hz,rfl,hp,?_⟩
  intro a
  have ht0 : |(0 : ℝ)| < ε := by simpa using hε
  have hl : Tendsto (fun t : ℝ => (t,z)) (𝓝 0) (𝓝 ((0 : ℝ),z)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have he := hr t ht
    have hn : NRegular B (fun r : ℝ × Rn d => F r.1 (C.lift i r.2)) (t,z) := by
      refine ⟨p,he.mono (fun _ hq => hq.1),?_⟩
      exact (moveNSmooth A B i p hz hs.1 ((B.c p).map_source hp) hc t).congr_of_eventuallyEq
        (he.mono fun _ hq => hq.2.1)
    have hg : PRegular (fun r : ℝ × Rn d => G r.1 (C.lift i r.2)) (t,z) :=
      (movePotSmooth A K hY o i hz hs.2 hv hc t).congr (he.mono fun _ hq => hq.2.2)
    refine ⟨?_,?_,?_⟩
    · have ha := (hN a (ℝ × Rn d) _ (t,z) hn).1
      simpa only [hF] using ha
    · have ha := (hP a (ℝ × Rn d) _ (t,z) hg).1
      simpa only [hG] using ha
    · filter_upwards [he] with r hq
      rw [hF,inv_smul_smul]
      exact hq.1
  · apply (lineVelocity (nView C B h i p z)
      (χ ((A.c i).symm z) • tensionN A B i p (nView C B h i p) z)).congr_of_eventuallyEq
    filter_upwards [hl.eventually (hr 0 ht0)] with t ht
    rw [hF,inv_smul_smul]
    exact ht.2.1
  · intro y
    apply (lineVelocity (pView C j h i z y)
      (χ ((A.c i).symm z) * tensionPot A K o i (pView C j h i) z y)).congr_of_eventuallyEq
    filter_upwards [hl.eventually (hr 0 ht0)] with t ht
    rw [hG,inv_smul_smul]
    exact congrFun ht.2.2 y

end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.Cutoff
end
