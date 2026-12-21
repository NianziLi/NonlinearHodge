import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormProductRetraction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
Real Lie charts on the group obtained by dividing a real Lie covering
by its periods. The charts are obtained from local sections of the
covering. We verify the changes of coordinates and both group laws.
-/

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Algebra.LieAlgebras.Reductive

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w

def HasSheets {A K : Type*} [TopologicalSpace A] (p : A → K) : Prop :=
  ∀ a : A, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ Set.InjOn p U

/-- A real atlas in vector coordinates, with smooth changes of charts,
multiplication, inversion and covering projection. The last condition
identifies its inverse charts with projected charts of the covering space. -/
def RealLieAtlas (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type v} [TopologicalSpace A] [ChartedSpace E A]
    {K : Type w} [Group K] [TopologicalSpace K] (p : A → K) : Prop :=
  ∃ c : K → OpenPartialHomeomorph K E,
    (∀ x, x ∈ (c x).source) ∧
    (∀ x y, ContDiffOn ℝ ∞ ((c y) ∘ (c x).symm)
      ((c x).target ∩ (c x).symm ⁻¹' (c y).source)) ∧
    (∀ x y, ContDiffAt ℝ ∞ (fun z : E × E =>
      c (x * y) ((c x).symm z.1 * (c y).symm z.2)) (c x x,c y y)) ∧
    (∀ x, ContDiffAt ℝ ∞ (fun z : E => c (x⁻¹) (((c x).symm z)⁻¹)) (c x x)) ∧
    (∀ a : A, ContDiffAt ℝ ∞
      (fun z : E => c (p a) (p ((chartAt E a).symm z))) (chartAt E a a)) ∧
    ∀ x, ∃ a : A, p a = x ∧ c x x = chartAt E a a ∧
      ∀ z, (c x).symm z = p ((chartAt E a).symm z)

theorem centeredSheet {A K : Type*} [TopologicalSpace A] [TopologicalSpace K]
    (p : A → K) (hp : Continuous p) (opn : IsOpenMap p)
    (loc : HasSheets p) (a : A) :
    ∃ e : OpenPartialHomeomorph K A,
      p a ∈ e.source ∧ e (p a) = a ∧ ∀ b, e.symm b = p b := by
  classical
  obtain ⟨V,hV,hav,hi⟩ := loc a
  have aux (y : K) : ∃ b : A, y ∈ p '' V → b ∈ V ∧ p b = y := by
    by_cases h : y ∈ p '' V
    · obtain ⟨b,hb,he⟩ := h
      exact ⟨b,fun _ => ⟨hb,he⟩⟩
    · exact ⟨a,fun hy => False.elim (h hy)⟩
  let s : K → A := fun y => Classical.choose (aux y)
  have hs (y : K) : y ∈ p '' V → s y ∈ V ∧ p (s y) = y :=
    Classical.choose_spec (aux y)
  have left (b : A) (hb : b ∈ V) : s (p b) = b :=
    hi (hs _ ⟨b,hb,rfl⟩).1 hb (hs _ ⟨b,hb,rfl⟩).2
  have hc : ContinuousOn s (p '' V) := by
    intro y hy
    apply tendsto_nhds.mpr
    intro W hW hyW
    have hn : p '' (V ∩ W) ∈ 𝓝 y :=
      (opn _ (hV.inter hW)).mem_nhds
        ⟨s y,⟨(hs y hy).1,hyW⟩,(hs y hy).2⟩
    refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hn) ?_
    rintro z ⟨b,⟨hb,hw⟩,he⟩
    have hz := hs z ⟨b,hb,he⟩
    have eq : s z = b := hi hz.1 hb (hz.2.trans he.symm)
    change s z ∈ W
    rw [eq]
    exact hw
  let e : OpenPartialHomeomorph K A := {
    toFun := s
    invFun := p
    source := p '' V
    target := V
    map_source' := fun y hy => (hs y hy).1
    map_target' := fun b hb => ⟨b,hb,rfl⟩
    left_inv' := fun y hy => (hs y hy).2
    right_inv' := left
    open_source := opn V hV
    open_target := hV
    continuousOn_toFun := hc
    continuousOn_invFun := hp.continuousOn }
  exact ⟨e,⟨a,hav,rfl⟩,left a hav,fun _ => rfl⟩

private theorem inverseSheet {A K : Type*} [TopologicalSpace A] [TopologicalSpace K]
    (p : A → K) (hp : Continuous p) (opn : IsOpenMap p)
    (onto : Function.Surjective p) (loc : HasSheets p) (x : K) :
    ∃ e : OpenPartialHomeomorph K A,
      x ∈ e.source ∧ ∀ a, e.symm a = p a := by
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨e,h,_,he⟩ := centeredSheet p hp opn loc a
  exact ⟨e,h,he⟩

/-- Descent of a real Lie atlas along a locally injective homomorphism
having a compact set of representatives. The operations on the source
are supplied separately so that an additive vector factor can be used
together with a multiplicative Lie group without changing charts. -/
theorem realCoverCharts (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type v} [TopologicalSpace A] [ChartedSpace E A]
    [IsManifold 𝓘(ℝ,E) ∞ A]
    {K : Type w} [Group K] [TopologicalSpace K] [T2Space K]
    (p : A → K) (m : A × A → A) (j : A → A)
    (hp : Continuous p) (loc : HasSheets p)
    (hm : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ m)
    (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j)
    (pm : ∀ a b, p (m (a,b)) = p a * p b)
    (pj : ∀ a, p (j a) = (p a)⁻¹)
    (cancel : ∀ a b, m (m (a,j a),b) = b)
    (window : ∃ D : Set A, IsCompact D ∧ ∀ k, ∃ a ∈ D, p a = k) :
    CompactSpace K ∧ IsOpenMap p ∧ RealLieAtlas E p := by
  classical
  obtain ⟨D,hD,rep⟩ := window
  have onto : Function.Surjective p := by
    intro k
    obtain ⟨a,_,ha⟩ := rep k
    exact ⟨a,ha⟩
  have ck : CompactSpace K := by
    have e : p '' D = univ := Set.eq_univ_of_forall (fun k => rep k)
    have h := hD.image hp
    rw [e] at h
    exact ⟨h⟩
  have deck (a b : A) (e : p a = p b) :
      ∃ d : A → A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d ∧
        d a = b ∧ ∀ z, p (d z) = p z := by
    have ht : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
        (fun z : A => m (z,j a)) :=
      hm.comp (contMDiff_id.prodMk contMDiff_const)
    refine ⟨fun z => m (m (z,j a),b),hm.comp (ht.prodMk contMDiff_const),
      cancel a b,?_⟩
    intro z
    rw [pm,pm,pj,e,mul_assoc,inv_mul_cancel,mul_one]
  have opn : IsOpenMap p := by
    intro U hU
    have sat : IsOpen (p ⁻¹' (p '' U)) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro a ⟨b,hb,he⟩
      obtain ⟨d,hd,da,dp⟩ := deck a b he.symm
      have hda : a ∈ d ⁻¹' U := by
        change d a ∈ U
        rw [da]
        exact hb
      refine Filter.mem_of_superset ((hU.preimage hd.continuous).mem_nhds hda) ?_
      intro z hz
      exact ⟨d z,hz,dp z⟩
    have e : p '' (D ∩ (p ⁻¹' (p '' U))ᶜ) = (p '' U)ᶜ := by
      ext k
      constructor
      · rintro ⟨a,⟨_,ha⟩,rfl⟩
        exact ha
      · intro hk
        obtain ⟨a,ha,ea⟩ := rep k
        refine ⟨a,⟨ha,?_⟩,ea⟩
        change p a ∉ p '' U
        rw [ea]
        exact hk
    have closed := ((hD.inter_right sat.isClosed_compl).image hp).isClosed
    rw [e] at closed
    exact isClosed_compl_iff.mp closed
  let s := fun k => Classical.choose (inverseSheet p hp opn onto loc k)
  have hs (k : K) : k ∈ (s k).source ∧ ∀ a, (s k).symm a = p a :=
    Classical.choose_spec (inverseSheet p hp opn onto loc k)
  have back (y k : K) (hk : k ∈ (s y).source) : p (s y k) = k :=
    ((hs y).2 _).symm.trans ((s y).left_inv hk)
  have liftSmooth (y : K) (a : A) (ha : p a ∈ (s y).source) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((s y) ∘ p) a := by
    obtain ⟨d,hd,da,dp⟩ := deck a (s y (p a)) (back y _ ha).symm
    obtain ⟨U,hU,hu,hi⟩ := loc (s y (p a))
    have cp : ContinuousAt p a := hp.continuousAt
    have cs : ContinuousAt ((s y) ∘ p) a := ((s y).continuousAt ha).comp cp
    have cd : ContinuousAt d a := hd.continuous.continuousAt
    have hda : d a ∈ U := by rw [da]; exact hu
    have h₁ : ∀ᶠ z in 𝓝 a, p z ∈ (s y).source :=
      cp ((s y).open_source.mem_nhds ha)
    have h₂ : ∀ᶠ z in 𝓝 a, s y (p z) ∈ U := cs (hU.mem_nhds hu)
    have h₃ : ∀ᶠ z in 𝓝 a, d z ∈ U := cd (hU.mem_nhds hda)
    apply (hd a).congr_of_eventuallyEq
    exact (h₁.and (h₂.and h₃)).mono fun z hz =>
      hi hz.2.1 hz.2.2 ((back y _ hz.1).trans (dp z).symm)
  let d := fun x : K => chartAt E (s x x)
  let c := fun x : K => (s x).trans (d x)
  have mc (x : K) : x ∈ (c x).source := ⟨(hs x).1,mem_chart_source E _⟩
  have eqs (x : K) (z : E) : (c x).symm z = p ((d x).symm z) := (hs x).2 _
  have center (x : K) : p ((d x).symm (c x x)) = x :=
    (eqs x _).symm.trans ((c x).left_inv (mc x))
  have read (x : K) (z : E) (hz : z ∈ (c x).target) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (d x).symm z := by
    have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (d x).symm (d x).target := by
      dsimp only [d]
      apply contMDiffOn_chart_symm
    exact h.contMDiffAt ((d x).open_target.mem_nhds hz.1)
  have write (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
      (f : B → A) (z : B) (hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ f z)
      (y : K) (hy : p (f z) ∈ (c y).source) :
      ContDiffAt ℝ ∞ (fun t => c y (p (f t))) z := by
    have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (d y) (d y).source := by
      dsimp only [d]
      apply contMDiffOn_chart
    have hy' : s y (p (f z)) ∈ (d y).source := hy.2
    apply contMDiffAt_iff_contDiffAt.mp
    change ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ ((d y) ∘ (((s y) ∘ p) ∘ f)) z
    exact (h.contMDiffAt ((d y).open_source.mem_nhds hy')).comp z
      ((liftSmooth y (f z) hy.1).comp z hf)
  refine ⟨ck,opn,c,mc,?_,?_,?_,?_,?_⟩
  · intro x y z hz
    have hy : p ((d x).symm z) ∈ (c y).source := by
      rw [← eqs]
      exact hz.2
    have h := write E (d x).symm z (read x z hz.1) y hy
    change ContDiffWithinAt ℝ ∞ (fun w => c y ((c x).symm w)) _ z
    simp only [eqs]
    exact h.contDiffWithinAt
  · intro x y
    let z := (c x x,c y y)
    let v : E × E → A × A := fun w => ((d x).symm w.1,(d y).symm w.2)
    have fl : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (@Prod.fst E E) z :=
      contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℝ E E).contDiff.contDiffAt
    have fr : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (@Prod.snd E E) z :=
      contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.snd ℝ E E).contDiff.contDiffAt
    have hv : ContMDiffAt 𝓘(ℝ,E × E) ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) ∞ v z :=
      ((read x _ ((c x).map_source (mc x))).comp z fl).prodMk
        ((read y _ ((c y).map_source (mc y))).comp z fr)
    have hit : p ((m ∘ v) z) ∈ (c (x * y)).source := by
      dsimp only [Function.comp_apply,v,z]
      rw [pm,center,center]
      exact mc _
    have h := write (E × E) (m ∘ v) z ((hm _).comp z hv) (x * y) hit
    simpa only [Function.comp_apply,v,z,pm,eqs] using h
  · intro x
    have hr := read x _ ((c x).map_source (mc x))
    have hit : p ((j ∘ (d x).symm) (c x x)) ∈ (c (x⁻¹)).source := by
      rw [Function.comp_apply,pj,center]
      exact mc _
    have h := write E (j ∘ (d x).symm) (c x x)
      ((hj _).comp _ hr) (x⁻¹) hit
    simpa only [Function.comp_apply,pj,eqs] using h
  · intro a
    let e := chartAt E a
    have ha : a ∈ e.source := mem_chart_source E a
    have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := by
      dsimp only [e]
      apply contMDiffOn_chart_symm
    refine write E e.symm (e a)
      (h.contMDiffAt (e.open_target.mem_nhds (e.map_source ha))) (p a) ?_
    rw [e.left_inv ha]
    exact mc _
  · intro x
    exact ⟨s x x,back x x (hs x).1,rfl,eqs x⟩

/- The next construction uses the same local sections over either scalar
field. The normalization at one makes the differential of a descended
inclusion computable in the original covering coordinates. -/

def selectedCharts (E : Type*) [TopologicalSpace E] {M : Type*} [TopologicalSpace M]
    (c : M → OpenPartialHomeomorph M E) (hc : ∀ x, x ∈ (c x).source) :
    ChartedSpace E M where
  atlas := Set.range c
  chartAt := c
  mem_chart_source := hc
  chart_mem_atlas := fun x => ⟨x,rfl⟩

theorem selectedManifold {𝕜 E M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M]
    {n : WithTop ENat} (c : M → OpenPartialHomeomorph M E)
    (hc : ∀ x, x ∈ (c x).source)
    (h : ∀ x y, ContDiffOn 𝕜 n ((c y) ∘ (c x).symm)
      ((c x).target ∩ (c x).symm ⁻¹' (c y).source)) :
    letI := selectedCharts E c hc
    IsManifold 𝓘(𝕜,E) n M := by
  letI := selectedCharts E c hc
  letI hg : HasGroupoid M (contDiffGroupoid n 𝓘(𝕜,E)) := by
    refine ⟨?_⟩
    intro e f he hf
    obtain ⟨x,rfl⟩ := (show e ∈ Set.range c from he)
    obtain ⟨y,rfl⟩ := (show f ∈ Set.range c from hf)
    refine ⟨?_,?_⟩
    · refine (h x y).mono ?_
      intro z hz
      first | exact hz.1 | exact hz.2 | exact hz
    · refine (h y x).mono ?_
      intro z hz
      first | exact hz.1 | exact hz.2 | exact hz
  first | exact hg | exact ⟨hg⟩ | constructor <;> assumption

section Charts
variable {𝕜 E M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
  {n : WithTop ENat} [IsManifold 𝓘(𝕜,E) n M]

theorem smoothChart (x : M) {y : M} (hy : y ∈ (chartAt E x).source) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (chartAt E x) y := by
  have h : ContMDiffOn 𝓘(𝕜,E) 𝓘(𝕜,E) n (chartAt E x) (chartAt E x).source := by
    apply contMDiffOn_chart
  exact h.contMDiffAt ((chartAt E x).open_source.mem_nhds hy)

theorem smoothChartInverse (x : M) {v : E} (hv : v ∈ (chartAt E x).target) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (chartAt E x).symm v := by
  have h : ContMDiffOn 𝓘(𝕜,E) 𝓘(𝕜,E) n (chartAt E x).symm
      (chartAt E x).target := by apply contMDiffOn_chart_symm
  exact h.contMDiffAt ((chartAt E x).open_target.mem_nhds hv)

theorem chartChanges (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (n : WithTop ENat) [IsManifold 𝓘(𝕜,E) n M] :
    ∀ x y : M, ContDiffOn 𝕜 n ((chartAt E y) ∘ (chartAt E x).symm)
      ((chartAt E x).target ∩ (chartAt E x).symm ⁻¹' (chartAt E y).source) := by
  intro x y v hv
  have a := smoothChartInverse (𝕜 := 𝕜) (n := n) x hv.1
  have b := smoothChart (𝕜 := 𝕜) (n := n) y hv.2
  exact (contMDiffAt_iff_contDiffAt.mp (b.comp v a)).contDiffWithinAt
end Charts

/-- Local smooth right inverses, with the given manifold structures. -/
def SmoothSections (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : WithTop ENat)
    {A K : Type*} [TopologicalSpace A] [TopologicalSpace K]
    [ChartedSpace E A] [ChartedSpace F K] (p : A → K) : Prop :=
  ∀ y, ∃ b : K → A, ContMDiffAt 𝓘(𝕜,F) 𝓘(𝕜,E) n b y ∧
    ∀ᶠ z in 𝓝 y, p (b z) = z

theorem smoothBySections {𝕜 E F R : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup R] [NormedSpace 𝕜 R] {n : WithTop ENat}
    {A K H : Type*} [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace H]
    [ChartedSpace E A] [ChartedSpace F K] [ChartedSpace R H]
    {p : A → K} (s : SmoothSections 𝕜 E F n p) (g : K → H)
    (h : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,R) n (g ∘ p)) :
    ContMDiff 𝓘(𝕜,F) 𝓘(𝕜,R) n g := by
  intro y
  obtain ⟨b,hb,he⟩ := s y
  apply ((h (b y)).comp y hb).congr_of_eventuallyEq
  exact he.mono fun z hz => congrArg g hz.symm

theorem lieTopology (𝕜 E A : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Group A] [TopologicalSpace A] [ChartedSpace E A]
    (n : WithTop ENat) [LieGroup 𝓘(𝕜,E) n A] : IsTopologicalGroup A := by
  exact { continuous_mul := (contMDiff_mul (I := 𝓘(𝕜,E)) (n := n)).continuous
          continuous_inv := (contMDiff_inv (I := 𝓘(𝕜,E)) (n := n)).continuous }

/-- Descent of the Lie group structure along a covering homomorphism.
In particular this constructs the analytic charts on a finite central quotient. -/
theorem quotientCharts (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : WithTop ENat)
    {A K : Type*} [Group A] [TopologicalSpace A] [ChartedSpace E A]
    [LieGroup 𝓘(𝕜,E) n A] [Group K] [TopologicalSpace K]
    (p : A →* K) (hp : Continuous p) (opn : IsOpenMap p)
    (onto : Function.Surjective p) (loc : HasSheets p) :
    ∃ _ : ChartedSpace E K, LieGroup 𝓘(𝕜,E) n K ∧
      ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) n p ∧ SmoothSections 𝕜 E E n p ∧
      chartAt E (1 : K) 1 = chartAt E (1 : A) 1 ∧
      ∀ v, (chartAt E (1 : K)).symm v = p ((chartAt E (1 : A)).symm v) := by
  classical
  let a : K → A := fun x => if x = 1 then 1 else Classical.choose (onto x)
  have pa (x : K) : p (a x) = x := by
    by_cases hx : x = 1
    · subst x
      simp only [a,if_true,map_one]
    · simp only [a,if_neg hx]
      exact Classical.choose_spec (onto x)
  have aone : a 1 = 1 := if_pos rfl
  let s := fun x => Classical.choose (centeredSheet p hp opn loc (a x))
  have hs (x : K) : x ∈ (s x).source ∧ s x x = a x ∧ ∀ b, (s x).symm b = p b := by
    have h : p (a x) ∈ (s x).source ∧ s x (p (a x)) = a x ∧
        ∀ b, (s x).symm b = p b :=
      Classical.choose_spec (centeredSheet p hp opn loc (a x))
    rw [pa x] at h
    exact h
  have back (x y : K) (hy : y ∈ (s x).source) : p (s x y) = y :=
    ((hs x).2.2 _).symm.trans ((s x).left_inv hy)
  have lift (x : K) (b : A) (hb : p b ∈ (s x).source) :
      ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n ((s x) ∘ p) b := by
    let d : A → A := fun t => t * b⁻¹ * s x (p b)
    have hd : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) n d :=
      (contMDiff_id.mul contMDiff_const).mul contMDiff_const
    have db : d b = s x (p b) := by simp only [d,mul_inv_cancel,one_mul]
    have dp (t : A) : p (d t) = p t := by
      simp only [d,map_mul,map_inv,back x _ hb,mul_assoc,inv_mul_cancel,mul_one]
    obtain ⟨U,hU,hu,hi⟩ := loc (s x (p b))
    have cp : ContinuousAt p b := hp.continuousAt
    have cs : ContinuousAt ((s x) ∘ p) b := ((s x).continuousAt hb).comp cp
    have h₁ : ∀ᶠ t in 𝓝 b, p t ∈ (s x).source := cp ((s x).open_source.mem_nhds hb)
    have h₂ : ∀ᶠ t in 𝓝 b, s x (p t) ∈ U := cs (hU.mem_nhds hu)
    have h₃ : ∀ᶠ t in 𝓝 b, d t ∈ U :=
      hd.continuous.continuousAt (hU.mem_nhds (by rw [db]; exact hu))
    apply (hd b).congr_of_eventuallyEq
    filter_upwards [h₁,h₂,h₃] with t ht ht' ht''
    exact hi ht' ht'' ((back x _ ht).trans (dp t).symm)
  let d := fun x : K => chartAt E (a x)
  let c := fun x : K => (s x).trans (d x)
  have mc (x : K) : x ∈ (c x).source := by
    refine ⟨(hs x).1,?_⟩
    change s x x ∈ (d x).source
    rw [(hs x).2.1]
    exact mem_chart_source E _
  have eqs (x : K) (v : E) : (c x).symm v = p ((d x).symm v) := (hs x).2.2 _
  have read (x : K) (v : E) (hv : v ∈ (c x).target) :
      ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (d x).symm v :=
    smoothChartInverse (a x) hv.1
  have write (y : K) (b : A) (hb : p b ∈ (c y).source) :
      ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n ((c y) ∘ p) b := by
    have h : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (d y) (s y (p b)) :=
      smoothChart (a y) hb.2
    change ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n ((d y) ∘ ((s y) ∘ p)) b
    exact h.comp b (lift y b hb.1)
  have transitions (x y : K) : ContDiffOn 𝕜 n ((c y) ∘ (c x).symm)
      ((c x).target ∩ (c x).symm ⁻¹' (c y).source) := by
    intro v hv
    have hy : p ((d x).symm v) ∈ (c y).source := by rw [← eqs]; exact hv.2
    have h := (write y _ hy).comp v (read x v hv.1)
    change ContDiffWithinAt 𝕜 n (fun w => c y ((c x).symm w)) _ v
    simp only [eqs]
    exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt
  letI : ChartedSpace E K := selectedCharts E c mc
  letI : IsManifold 𝓘(𝕜,E) n K := selectedManifold c mc transitions
  have cp : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) n p := by
    intro b
    have hy := mc (p b)
    have h := smoothChartInverse (𝕜 := 𝕜) (n := n) (p b)
      ((c (p b)).map_source hy)
    apply (h.comp b (write _ _ hy)).congr_of_eventuallyEq
    have he : ∀ᶠ z in 𝓝 b, p z ∈ (c (p b)).source :=
      hp.continuousAt ((c (p b)).open_source.mem_nhds hy)
    exact he.mono fun z hz => ((c (p b)).left_inv hz).symm
  have cs (y : K) : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (s y) y := by
    have h := read y _ ((c y).map_source (mc y))
    have h' : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (c y) y := smoothChart y (mc y)
    apply (h.comp y h').congr_of_eventuallyEq
    have he : ∀ᶠ z in 𝓝 y, z ∈ (c y).source := (c y).open_source.mem_nhds (mc y)
    exact he.mono fun z hz => ((d y).left_inv hz.2).symm
  have sec (y : K) : ∀ᶠ z in 𝓝 y, p (s y z) = z :=
    ((s y).open_source.eventually_mem (hs y).1).mono fun z hz => back y z hz
  have hm : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) n
      (fun z : K × K => z.1 * z.2) := by
    intro z
    have h₁ : ContMDiffAt ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) n
        (fun t : K × K => s z.1 t.1) z := (cs z.1).comp z contMDiffAt_fst
    have h₂ : ContMDiffAt ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) n
        (fun t : K × K => s z.2 t.2) z := (cs z.2).comp z contMDiffAt_snd
    apply ((cp _).comp z (h₁.mul h₂)).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto z).eventually (sec z.1),
      (continuous_snd.tendsto z).eventually (sec z.2)] with t ht ht'
    change t.1 * t.2 = p (s z.1 t.1 * s z.2 t.2)
    rw [map_mul,ht,ht']
  have hi : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) n (fun z : K => z⁻¹) := by
    intro z
    apply ((cp _).comp z (cs z).inv).congr_of_eventuallyEq
    filter_upwards [sec z] with t ht
    change t⁻¹ = p ((s z t)⁻¹)
    rw [map_inv,ht]
  have lg : LieGroup 𝓘(𝕜,E) n K := { contMDiff_mul := hm, contMDiff_inv := hi }
  refine ⟨inferInstance,lg,cp,fun y => ⟨s y,cs y,sec y⟩,?_,?_⟩
  · change chartAt E (a 1) (s 1 1) = chartAt E (1 : A) 1
    rw [(hs 1).2.1,aone]
  · intro v
    change (c 1).symm v = _
    rw [eqs]
    dsimp only [d]
    rw [aone]

/-- A smooth inverse germ in vector coordinates with identity differential. -/
theorem inverseCoordinates {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {n : WithTop ENat} {f : E → E} {x : E}
    (hn : 1 ≤ n) (hf : ContDiffAt 𝕜 n f x)
    (hd : HasFDerivAt f (ContinuousLinearMap.id 𝕜 E) x) :
    ∃ b : E → E, ContDiffAt 𝕜 n b (f x) ∧ b (f x) = x ∧
      (∀ᶠ z in 𝓝 x, b (f z) = z) ∧ ∀ᶠ y in 𝓝 (f x), f (b y) = y := by
  let e := ContinuousLinearEquiv.refl 𝕜 E
  have hs : HasStrictFDerivAt f (e : E →L[𝕜] E) x := hf.hasStrictFDerivAt hd (lt_of_lt_of_le zero_lt_one hn).ne'
  let t := hs.toOpenPartialHomeomorph f
  have hx : x ∈ t.source := hs.mem_toOpenPartialHomeomorph_source
  have ht : t x ∈ t.target := t.map_source hx
  have hc : ContDiffAt 𝕜 n t.symm (t x) := by
    apply t.contDiffAt_symm (f₀' := e)
    all_goals
      try rw [t.left_inv hx]
      first | exact ht | exact hd | exact hf | exact hs
  refine ⟨t.symm,hc,t.left_inv hx,?_,?_⟩
  · exact (t.open_source.eventually_mem hx).mono fun z hz => t.left_inv hz
  · exact (t.open_target.eventually_mem ht).mono fun y hy => t.right_inv hy

/- A locally injective smooth homomorphism has injective differential.
A nonzero vector in the kernel would give a direction of zero derivative
at every translated point. Tilting a function having a strict minimum at
the identity gives a nearby interior minimum where this is impossible. -/
private theorem tiltedMinimum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) (f l : E → ℝ) (hf : ContinuousOn f U) (hl : Continuous l)
    (strict : ∀ y ∈ U, y ≠ x → f x < f y) :
    ∃ y ∈ U, ∃ δ : ℝ, 0 < δ ∧ IsLocalMin (fun z => f z + δ * l z) y := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have sub : Metric.sphere x r ⊆ U := fun y hy => hu (Metric.sphere_subset_closedBall hy)
  have step : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.sphere x r,
      f x + δ * l x < f y + δ * l y := by
    by_cases h : (Metric.sphere x r).Nonempty
    · let g := fun y => (f y - f x) / (|l x - l y| + 1)
      have pos (y : E) (hy : y ∈ Metric.sphere x r) : 0 < g y := by
        have ne : y ≠ x := by
          intro e
          have he := Metric.mem_sphere.mp hy
          rw [e,dist_self] at he
          exact hr.ne he
        exact div_pos (sub_pos.mpr (strict y (sub hy) ne)) (by positivity)
      have cg : ContinuousOn g (Metric.sphere x r) :=
        ((hf.mono sub).sub continuousOn_const).div
          (((continuous_const.sub hl).abs.add continuous_const).continuousOn)
          (fun _ _ => by positivity)
      obtain ⟨a,ha,hmin⟩ := (isCompact_sphere x r).exists_isMinOn h cg
      refine ⟨g a,pos a ha,?_⟩
      intro y hy
      have h₁ : g a * (|l x - l y| + 1) ≤ f y - f x :=
        (le_div_iff₀ (by positivity)).mp (hmin hy)
      have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (l x - l y)) (pos a ha).le
      have h₃ := pos a ha
      linarith
    · exact ⟨1,zero_lt_one,fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨δ,hδ,bound⟩ := step
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,hx⟩
    ((hf.mono hu).add (continuous_const.mul hl).continuousOn :
      ContinuousOn (fun z => f z + δ * l z) (Metric.closedBall x r))
  have interior : dist y x < r := by
    by_contra hn
    have eq := le_antisymm (Metric.mem_closedBall.mp hy) (le_of_not_gt hn)
    exact (not_lt_of_ge (hm hx)) (bound y (Metric.mem_sphere.mpr eq))
  exact ⟨y,hu hy,δ,hδ,hm.isLocalMin (Metric.closedBall_mem_nhds_of_mem interior)⟩

private theorem positiveGauge (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ ρ : F → ℝ, Differentiable ℝ ρ ∧ ρ 0 = 0 ∧ ∀ v ≠ 0, 0 < ρ v := by
  classical
  let b := Module.finBasis ℝ F
  let l := fun i => (b.coord i).toContinuousLinearMap
  let ρ := fun v : F => ∑ i, (l i v)^2
  have hd : Differentiable ℝ ρ := by
    unfold ρ
    fun_prop
  refine ⟨ρ,hd,by simp only [ρ,map_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero],?_⟩
  intro v hv
  have h : ∃ i, l i v ≠ 0 := by
    by_contra! hn
    apply hv
    apply b.repr.injective
    ext i
    rw [map_zero]
    exact hn i
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun j _ => sq_nonneg (l j v))
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

section RealInverse
variable {E F A K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Group A] [TopologicalSpace A] [ChartedSpace E A]
  [LieGroup 𝓘(ℝ,E) ∞ A] [Group K] [TopologicalSpace K] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ,F) ∞ K]

private theorem coveringDifferential (p : A →* K)
    (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ p) (loc : HasSheets p) :
    Function.Injective (fderiv ℝ (fun z => chartAt F (1 : K)
      (p ((chartAt E (1 : A)).symm z))) (chartAt E (1 : A) 1)) := by
  classical
  let c := chartAt E (1 : A)
  let d := chartAt F (1 : K)
  let x := c 1
  let y := d 1
  have hc : (1 : A) ∈ c.source := mem_chart_source E _
  have hd : (1 : K) ∈ d.source := mem_chart_source F _
  have hx : x ∈ c.target := c.map_source hc
  have hy : y ∈ d.target := d.map_source hd
  have cx : c.symm x = 1 := c.left_inv hc
  have dy : d.symm y = 1 := d.left_inv hd
  let h := fun z => d (p (c.symm z))
  have he : h x = y := by simp only [h,cx,map_one,y]
  have dh : ContDiffAt ℝ ∞ h x := by
    have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm x := smoothChartInverse 1 hx
    have h₂ : p (c.symm x) ∈ d.source := by rw [cx,map_one]; exact hd
    exact contMDiffAt_iff_contDiffAt.mp
      ((smoothChart (𝕜 := ℝ) (n := ∞) (1 : K) h₂).comp x ((hp _).comp x h₁))
  let D := fderiv ℝ h x
  have hdD : HasFDerivAt h D x := (dh.differentiableAt (by simp)).hasFDerivAt
  suffices hz : ∀ v, D v = 0 → v = 0 by
    intro a b hab
    exact sub_eq_zero.mp (hz (a-b) (by rw [map_sub,show D a = D b from hab,sub_self]))
  intro v hv
  by_contra hv'
  let basis := Module.finBasis ℝ E
  have hcoord : ∃ i, basis.repr v i ≠ 0 := by
    by_contra! hn
    apply hv'
    apply basis.repr.injective
    ext i
    rw [map_zero]
    exact hn i
  obtain ⟨i,hi⟩ := hcoord
  let l := (basis.coord i).toContinuousLinearMap
  have lv : l v ≠ 0 := hi
  let m := fun t : E × E => c (c.symm t.1 * c.symm t.2)
  let W := fun t : E × E => l (m t)
  have dm (u : E) (hu : u ∈ c.target) : ContDiffAt ℝ ∞ m (u,x) := by
    have a : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (@Prod.fst E E) (u,x) :=
      contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℝ E E).contDiff.contDiffAt
    have b : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (@Prod.snd E E) (u,x) :=
      contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.snd ℝ E E).contDiff.contDiffAt
    have hit : c.symm u * c.symm x ∈ c.source := by rw [cx,mul_one]; exact c.map_target hu
    have a' := (smoothChartInverse (𝕜 := ℝ) (n := ∞) (1 : A) hu).comp (u,x) a
    have b' := (smoothChartInverse (𝕜 := ℝ) (n := ∞) (1 : A) hx).comp (u,x) b
    exact contMDiffAt_iff_contDiffAt.mp
      ((smoothChart (𝕜 := ℝ) (n := ∞) (1 : A) hit).comp (u,x) (a'.mul b'))
  have dW (u : E) (hu : u ∈ c.target) : ContDiffAt ℝ ∞ W (u,x) :=
    l.contDiff.contDiffAt.comp (u,x) (dm u hu)
  let T := fun u : E => fderiv ℝ W (u,x)
  have der (u : E) (hu : u ∈ c.target) :
      HasFDerivAt (fun z => W (u,z)) ((T u).comp (ContinuousLinearMap.inr ℝ E E)) x := by
    have ht := ((dW u hu).differentiableAt (by simp)).hasFDerivAt
    have hj : HasFDerivAt (fun z : E => (u,z)) (ContinuousLinearMap.inr ℝ E E) x :=
      (hasFDerivAt_const (𝕜 := ℝ) u x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
    exact ht.comp x hj
  have atx : T x (0,v) = l v := by
    have ha : HasFDerivAt (fun z => W (x,z)) l x := by
      apply l.hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [c.open_target.eventually_mem hx] with z hz
      simp only [W,m,cx,one_mul,c.right_inv hz]
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) ((der x hx).unique ha)
  have ct : ContinuousAt (fun u => T u (0,v)) x := by
    have hw := (dW x hx).continuousAt_fderiv (by simp)
    have hj : ContinuousAt (fun u : E => (u,x)) x :=
      continuousAt_id.prodMk continuousAt_const
    have ht : ContinuousAt T x := hw.tendsto.comp hj.tendsto
    exact ht.clm_apply continuousAt_const
  obtain ⟨N,hN,hn,hinj⟩ := loc 1
  let U := {u : E | u ∈ c.target ∧ c.symm u ∈ N ∧ p (c.symm u) ∈ d.source ∧ T u (0,v) ≠ 0}
  have hU : U ∈ 𝓝 x := by
    have ca : ContinuousAt c.symm x := c.symm.continuousAt hx
    have cp : ContinuousAt (fun z => p (c.symm z)) x := hp.continuous.continuousAt.comp ca
    have ha : ∀ᶠ z in 𝓝 x, c.symm z ∈ N := ca (hN.mem_nhds (by rw [cx]; exact hn))
    have hb : ∀ᶠ z in 𝓝 x, p (c.symm z) ∈ d.source :=
      cp (d.open_source.mem_nhds (by
        change p (c.symm x) ∈ d.source
        rw [cx,map_one]
        exact hd))
    have hv0 : T x (0,v) ≠ 0 := by rw [atx]; exact lv
    have hvn : ∀ᶠ z in 𝓝 x, T z (0,v) ≠ 0 :=
      ct (isClosed_singleton.isOpen_compl.mem_nhds hv0)
    exact (c.open_target.eventually_mem hx).and (ha.and (hb.and hvn))
  obtain ⟨ρ,hρ,ρ0,ρpos⟩ := positiveGauge F
  let cost := fun u => ρ (h u - y)
  have cc : ContinuousOn cost U := by
    intro u hu
    have ca := c.symm.continuousAt hu.1
    have cp : ContinuousAt (fun z => p (c.symm z)) u :=
      (hp.continuous.tendsto (c.symm u)).comp ca.tendsto
    have cb : ContinuousAt h u :=
      (d.continuousAt hu.2.2.1).tendsto.comp cp.tendsto
    have cs : ContinuousAt (fun z => h z - y) u := cb.sub continuousAt_const
    have hc' : ContinuousAt cost u :=
      (hρ.continuous.tendsto (h u - y)).comp cs.tendsto
    exact hc'.continuousWithinAt
  have strict (u : E) (hu : u ∈ U) (ne : u ≠ x) : cost x < cost u := by
    have hne : h u ≠ y := by
      intro eq
      have ee : p (c.symm u) = 1 := d.injOn hu.2.2.1 hd eq
      have eu : c.symm u = 1 := hinj hu.2.1 hn (ee.trans (map_one p).symm)
      exact ne ((c.right_inv hu.1).symm.trans (congrArg c eu))
    simp only [cost,he,sub_self,ρ0]
    exact ρpos _ (sub_ne_zero.mpr hne)
  obtain ⟨u,hu,δ,hδ,hmin⟩ := tiltedMinimum hU cost l cc l.continuous strict
  let ψ := fun t => ρ (d (p (c.symm u) * d.symm t) - y)
  have dψ : DifferentiableAt ℝ ψ (h x) := by
    rw [he]
    have a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ d.symm y := smoothChartInverse 1 hy
    have b : p (c.symm u) * d.symm y ∈ d.source := by rw [dy,mul_one]; exact hu.2.2.1
    have dc : ContDiffAt ℝ ∞ (fun t => d (p (c.symm u) * d.symm t)) y :=
      contMDiffAt_iff_contDiffAt.mp ((smoothChart (𝕜 := ℝ) (n := ∞) (1 : K) b).comp y
        (contMDiffAt_const.mul a))
    exact (hρ _).comp y ((dc.differentiableAt (by simp)).sub (differentiableAt_const _))
  let M := fun z => m (u,z)
  have mx : M x = u := by simp only [M,m,cx,mul_one,c.right_inv hu.1]
  have cm : ContinuousAt M x := (dm u hu.1).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)
  have eq : ∀ᶠ z in 𝓝 x, cost (M z) = ψ (h z) := by
    letI : IsTopologicalGroup A := lieTopology ℝ E A ∞
    have ca := c.symm.continuousAt hx
    have cb : ContinuousAt (fun z => c.symm u * c.symm z) x := continuousAt_const.mul ca
    have hc' : c.symm u * c.symm x ∈ c.source := by rw [cx,mul_one]; exact c.map_target hu.1
    have h₁ : ∀ᶠ z in 𝓝 x, c.symm u * c.symm z ∈ c.source := cb (c.open_source.mem_nhds hc')
    filter_upwards [h₁,hU] with z hz hz'
    simp only [cost,M,m,ψ,h,c.left_inv hz,d.left_inv hz'.2.2.1,map_mul]
  have hm' : IsLocalMin (fun z => ψ (h z) + δ • W (u,z)) x := by
    have ht : Tendsto M (𝓝 x) (𝓝 u) := by rw [← mx]; exact cm
    have hh : ∀ᶠ z in 𝓝 x, cost u + δ * l u ≤ cost (M z) + δ * l (M z) :=
      ht.eventually hmin
    change ∀ᶠ z in 𝓝 x, ψ (h x) + δ * l (M x) ≤ ψ (h z) + δ * l (M z)
    filter_upwards [hh,eq] with z hz heq
    rw [← eq.self_of_nhds,← heq,mx]
    exact hz
  have dd := (dψ.hasFDerivAt.comp x hdD).add ((der u hu.1).const_smul δ)
  have zero := dd.fderiv.symm.trans hm'.fderiv_eq_zero
  have ev := congrArg (fun L : E →L[ℝ] ℝ => L v) zero
  change fderiv ℝ ψ (h x) (D v) + δ * T u (0,v) = 0 at ev
  rw [hv,map_zero,zero_add] at ev
  exact mul_ne_zero hδ.ne' hu.2.2.2 ev

/-- A smooth open covering homomorphism of finite-dimensional real Lie
groups has smooth local sections. No smoothness of its inverse is assumed. -/
theorem smoothCoverSections (p : A →* K) (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ p)
    (opn : IsOpenMap p) (onto : Function.Surjective p) (loc : HasSheets p) :
    SmoothSections ℝ E F ∞ p := by
  classical
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c := chartAt E (1 : A)
  let d := chartAt F (1 : K)
  let x := c 1
  have hc : (1 : A) ∈ c.source := mem_chart_source E _
  have hd : (1 : K) ∈ d.source := mem_chart_source F _
  have hx : x ∈ c.target := c.map_source hc
  have cx : c.symm x = 1 := c.left_inv hc
  let f := fun z => d (p (c.symm z))
  have fe : f x = d 1 := by simp only [f,cx,map_one]
  have cf : ContDiffAt ℝ ∞ f x := by
    have a : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm x := smoothChartInverse 1 hx
    have b : p (c.symm x) ∈ d.source := by rw [cx,map_one]; exact hd
    exact contMDiffAt_iff_contDiffAt.mp
      ((smoothChart (𝕜 := ℝ) (n := ∞) (1 : K) b).comp x ((hp _).comp x a))
  let D := fderiv ℝ f x
  have hinj : Function.Injective D.toLinearMap := coveringDifferential p hp loc
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  let J := R.toContinuousLinearMap
  have idD : J.comp D = ContinuousLinearMap.id ℝ E := by
    ext z
    first | exact hR z | exact DFunLike.congr_fun hR z
  have hd' : HasFDerivAt (J ∘ f) (ContinuousLinearMap.id ℝ E) x := by
    rw [← idD]
    exact J.hasFDerivAt.comp x (cf.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨b,hb,be,bl,_⟩ := inverseCoordinates (n := ∞) (by simp)
    (J.contDiff.contDiffAt.comp x cf) hd'
  let s := fun y : K => c.symm (b (J (d y)))
  have b1 : b (J (d 1)) = x := by rw [← fe]; exact be
  have cs : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s 1 := by
    have h₁ := smoothChart (𝕜 := ℝ) (n := ∞) (1 : K) hd
    have h₂ : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ J (d 1) :=
      contMDiffAt_iff_contDiffAt.mpr J.contDiff.contDiffAt
    have h₃ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b (J (d 1)) := by
      rw [← fe]
      exact contMDiffAt_iff_contDiffAt.mpr hb
    have h₄ : b (J (d 1)) ∈ c.target := by rw [b1]; exact hx
    exact (smoothChartInverse (𝕜 := ℝ) (n := ∞) (1 : A) h₄).comp 1
      (h₃.comp 1 (h₂.comp 1 h₁))
  have left : ∀ᶠ z in 𝓝 (1 : A), s (p z) = z := by
    have t : Tendsto c (𝓝 (1 : A)) (𝓝 x) := c.continuousAt hc
    filter_upwards [t.eventually bl,c.open_source.eventually_mem hc] with z hz hz'
    change b (J (d (p (c.symm (c z))))) = c z at hz
    rw [c.left_inv hz'] at hz
    change c.symm (b (J (d (p z)))) = z
    rw [hz,c.left_inv hz']
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp left
  have right : ∀ᶠ y in 𝓝 (1 : K), p (s y) = y := by
    have h : p '' U ∈ 𝓝 (1 : K) := (opn U ho).mem_nhds ⟨1,hu,map_one p⟩
    filter_upwards [h] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [show s (p z) = z from hU hz]
  intro y
  obtain ⟨a,rfl⟩ := onto y
  let t := fun z : K => (p a)⁻¹ * z
  have ct : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ t := contMDiff_const.mul contMDiff_id
  have te : t (p a) = 1 := inv_mul_cancel _
  have cs' : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s (t (p a)) := by rw [te]; exact cs
  refine ⟨fun z => a * s (t z),contMDiffAt_const.mul (cs'.comp _ (ct _)),?_⟩
  have ht : Tendsto t (𝓝 (p a)) (𝓝 1) := by rw [← te]; exact ct.continuous.continuousAt
  filter_upwards [ht.eventually right] with z hz
  rw [map_mul,hz]
  simp only [t,← mul_assoc,mul_inv_cancel,one_mul]
end RealInverse

end ComplexFiberBundle.Algebra.LieAlgebras.Reductive
end
