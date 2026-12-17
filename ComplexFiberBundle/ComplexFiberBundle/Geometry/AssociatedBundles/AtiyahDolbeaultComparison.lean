import ComplexFiberBundle.Geometry.AssociatedBundles.AtiyahCechCocycles

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Theorem237
universe u
variable {R S G Y : ComplexManifold.{u}}
variable [Group G.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {P : PrincipalGeometry R S G} {A : Coefficients G V} {B : Coefficients G W}
variable [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
variable {F H : MixedTable S V}

/- The smooth partition of unity supplies the contracting homotopy on
   every cover. Its finite support has a uniform bound locally. -/

structure Weights (O : PointCover S) where
  a : S.carrier → S.carrier → ℂ
  J : S.carrier → Finset S.carrier
  total : ∀ s, ∑ i ∈ J s, a i s = 1
  inside : ∀ s i, i ∈ J s → s ∈ O.U i
  vanish : ∀ s i, i ∉ J s → a i s = 0
  cut : ∀ i s, s ∉ O.U i → ∀ᶠ t in 𝓝 s, a i t = 0
  bound : ∀ s, ∃ I : Finset S.carrier, ∀ᶠ t in 𝓝 s, J t ⊆ I
  smooth : ∀ i (p : S.model → S.carrier) x, Plot S p x →
    ContDiffAt ℝ ∞ (fun z => a i (p z)) x

theorem weights_nonempty (O : PointCover S) : Nonempty (Weights O) := by
  classical
  letI : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  letI : ProperSpace S.model := FiniteDimensional.proper ℝ S.model
  letI : WeaklyLocallyCompactSpace S.carrier := by
    constructor
    intro x
    let c := chartAt S.model x
    have hx : x ∈ c.source := mem_chart_source S.model x
    have ht := c.open_target.mem_nhds (c.map_source hx)
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
    have hc : IsCompact (c.symm '' Metric.closedBall (c x) r) :=
      (isCompact_closedBall (c x) r).image_of_continuousOn
        (c.continuousOn_symm.mono hsub)
    have hn : c.symm '' Metric.closedBall (c x) r ∈ 𝓝 x := by
      have pre : c ⁻¹' Metric.closedBall (c x) r ∈ 𝓝 x :=
        (c.continuousOn.continuousAt (c.open_source.mem_nhds hx))
          (Metric.closedBall_mem_nhds (c x) hr)
      filter_upwards [c.open_source.mem_nhds hx,pre] with y hy hcy
      exact ⟨c y,hcy,c.left_inv hy⟩
    refine ⟨c.symm '' Metric.closedBall (c x) r,?_⟩
    constructor <;> assumption
  letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  obtain ⟨ρ,subord⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,S.model)) isClosed_univ O.U O.op
    (fun x _ => Set.mem_iUnion.mpr ⟨x,O.center x⟩)
  have lf : LocallyFinite (fun i => Function.support (ρ i)) := ρ.locallyFinite
  have hm (x i : S.carrier) : i ∈ ρ.finsupport x ↔ ρ i x ≠ 0 := by
    simp [Function.mem_support]
  refine ⟨⟨fun i s => (ρ i s : ℂ),fun s => ρ.finsupport s,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s
    exact_mod_cast ρ.sum_finsupport s (Set.mem_univ s)
  · intro s i hi
    have hs : s ∈ Function.support (ρ i) := (hm s i).mp hi
    exact subord i (subset_closure hs)
  · intro s i hi
    have hz : ρ i s = 0 := not_not.mp (fun hn => hi ((hm s i).mpr hn))
    simp only [hz,Complex.ofReal_zero]
  · intro i s hs
    have ho : s ∉ tsupport (ρ i) := fun ht => hs (subord i ht)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ho] with t ht
    have hz : ρ i t = 0 := by
      apply not_not.mp
      exact fun hn => ht (subset_closure hn)
    simp only [hz,Complex.ofReal_zero]
  · intro s
    obtain ⟨U,hU,hf⟩ := lf s
    refine ⟨hf.toFinset,?_⟩
    filter_upwards [hU] with t ht
    intro i hi
    have hs : t ∈ Function.support (ρ i) := (hm t i).mp hi
    refine hf.mem_toFinset.mpr ⟨t,?_⟩
    constructor <;> assumption
  · intro i p x hp
    obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp
      (show {z | MDifferentiableAt 𝓘(ℂ,S.model) (modelI S) p z} ∈ 𝓝 x from hp)
    have hd : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ,S.model) (modelI S) p z :=
      fun z hz => hU hz
    have sm := Submersion.smoothAt_of_holomorphicCoordinate hu hd x hx
    have hr : ContDiffAt ℝ ∞ (fun z => (ρ i (p z) : ℝ)) x :=
      contMDiffAt_iff_contDiffAt.mp ((ρ i).contMDiff.contMDiffAt.comp x sm)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hr

variable {O : PointCover S}

def average (r : Weights O) (b : S.carrier → Raw S V) : Raw S V :=
  fun k s => ∑ j ∈ r.J s, r.a j s • b j k s

omit [IsScalarTower ℝ ℂ S.model] in
theorem average_apply (r : Weights O) (b : S.carrier → Raw S V)
    (k s : S.carrier) (v : S.model) :
    average r b k s v = ∑ j ∈ r.J s, r.a j s • b j k s v := by
  unfold average
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

theorem regular_average (r : Weights O) (b : S.carrier → Raw S V)
    {s : S.carrier} (loc : ∀ j, s ∈ O.U j → Regular P (b j) s) :
    Regular P (average r b) s := by
  classical
  intro k hk p x e hp v L
  let term (j : S.carrier) (z : S.model) := r.a j (p z) * sample (b j) k p v L z
  have ht (j : S.carrier) : ContDiffAt ℝ ∞ (term j) x := by
    by_cases hj : s ∈ O.U j
    · exact (r.smooth j p x hp).mul (loc j hj k hk p x e hp v L)
    · have hn : ∀ᶠ t in 𝓝 (p x), r.a j t = 0 := by
        rw [e]
        exact r.cut j s hj
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hn] with z hz
      dsimp only [term]
      rw [hz,zero_mul]
  have hs (I : Finset S.carrier) :
      ContDiffAt ℝ ∞ (fun z => ∑ j ∈ I, term j z) x := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply contDiffAt_const
    | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (ht i).add ih
  obtain ⟨I,hI⟩ := r.bound (p x)
  apply (hs I).congr_of_eventuallyEq
  filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hI] with z hz
  calc
    sample (average r b) k p v L z = ∑ j ∈ r.J (p z), term j z := by
      dsimp only [sample,pulled,term]
      rw [average_apply,map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact map_smul L _ _
    _ = ∑ j ∈ I, term j z := by
      apply Finset.sum_subset hz
      intro j hj hn
      dsimp only [term]
      rw [r.vanish (p z) j hn,zero_mul]

/-- The smooth zero-cochain bᵢ = ∑ⱼ ρⱼ cᵢⱼ satisfies bᵢ − bⱼ = cᵢⱼ. -/
theorem cech_solve (c : Cech P A) :
    ∃ b : S.carrier → Raw S V,
      (∀ i s, s ∈ c.O.U i → Smooth P A (b i) s) ∧
      ∀ i j s, s ∈ c.O.U i → s ∈ c.O.U j → Same P s (b i - b j) (c.c i j) := by
  obtain ⟨r⟩ := weights_nonempty c.O
  refine ⟨fun i => average r (c.c i),?_,?_⟩
  · intro i s hi
    refine ⟨?_,regular_average r (c.c i) (fun j hj => (c.hol i j s hi hj).1.2)⟩
    intro k l hk hl v
    change average r (c.c i) l s v =
      A.move (transG P k l s) (average r (c.c i) k s v)
    rw [average_apply,average_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul,(c.hol i j s hi (r.inside s j hj)).1.1 k l hk hl v]
  · intro i j s hi hj k hk v
    change average r (c.c i) k s v - average r (c.c j) k s v = c.c i j k s v
    rw [average_apply,average_apply,← Finset.sum_sub_distrib]
    calc
      _ = ∑ l ∈ r.J s, r.a l s • c.c i j k s v := by
        apply Finset.sum_congr rfl
        intro l hl
        have q := c.cycle i j l s hi hj (r.inside s l hl) k hk v
        change c.c i j k s v + c.c j l k s v = c.c i l k s v at q
        rw [← smul_sub,← q,add_sub_cancel_right]
      _ = _ := by rw [← Finset.sum_smul,r.total,one_smul]

/-- The local derivatives of the zero-cochain agree on overlaps. -/
theorem cech_has_image (c : Cech P A) :
    ∃ z, IsDolbeaultImage P A (cechClass c) z := by
  obtain ⟨b,hb,e⟩ := cech_solve c
  let K : MixedTable S V := fun k p x v w L => dbar (b (p x)) k p x v w L
  have rep (i s : S.carrier) (hi : s ∈ c.O.U i) :
      Equal11 P s (dbar (b i)) K := by
    have germ : ∀ᶠ t in 𝓝 s, Same P t (b i - b s) (c.c i s) := by
      filter_upwards [(c.O.op i).mem_nhds hi,
        (c.O.op s).mem_nhds (c.O.center s)] with t ht hu
      exact e i s t ht hu
    have hc := c.hol i s s hi (c.O.center s)
    have hz := equal11_trans (smooth_germ germ hc.1).2 hc.2
    have hd := dbar_sub (hb i s hi).2 (hb s s (c.O.center s)).2
    intro k hk p x ex hp v w L
    have q := (hd k hk p x ex hp v w L).symm.trans (hz k hk p x ex hp v w L)
    change dbar (b i) k p x v w L - dbar (b s) k p x v w L = 0 at q
    change dbar (b i) k p x v w L = dbar (b (p x)) k p x v w L
    rw [ex]
    exact sub_eq_zero.mp q
  let u : Primitives P A K := ⟨c.O,b,hb,rep⟩
  refine ⟨class11 (globalOf u),K,u,?_,rfl⟩
  suffices q : CechBoundary P A (primitiveCocycle u) c from Quotient.sound q
  refine ⟨c.O,fun _ => 0,fun _ _ hs => ⟨hs,hs⟩,fun _ s _ => hol_zero P A s,?_⟩
  intro i j s hi hj k hk v
  have q := e i j s hi hj k hk v
  change (b i - b j) k s v - c.c i j k s v = (0 : V) - 0
  rw [q,sub_self,sub_zero]

theorem dolbeault_exists (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (c : CechH1 P A) : ∃ z, IsDolbeaultImage P A c z := by
  refine Quotient.inductionOn c ?_
  intro a
  exact cech_has_image a

/-- The forward Čech–Dolbeault map defined on every degree-one class. -/
def dolbeault (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (c : CechH1 P A) : Dolbeault11 P A :=
  Classical.choose (dolbeault_exists P A c)

theorem dolbeault_spec (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (c : CechH1 P A) : IsDolbeaultImage P A c (dolbeault P A c) :=
  Classical.choose_spec (dolbeault_exists P A c)

theorem dolbeault_injective (P : PrincipalGeometry R S G) (A : Coefficients G V) :
    Function.Injective (dolbeault P A) := by
  intro c d e
  have hc := dolbeault_spec P A c
  rw [e] at hc
  exact image_injective hc (dolbeault_spec P A d)

/-- The degree-one comparison equivalence, using global sections of
    the image sheaf of ∂̄ modulo global boundaries. -/
def comparisonEquiv (P : PrincipalGeometry R S G) (A : Coefficients G V) :
    CechH1 P A ≃ {z : Dolbeault11 P A //
      ∃ (K : MixedTable S V) (u : Primitives P A K), class11 (globalOf u) = z} := by
  let f : CechH1 P A → {z : Dolbeault11 P A //
      ∃ (K : MixedTable S V) (u : Primitives P A K), class11 (globalOf u) = z} :=
    fun c => ⟨dolbeault P A c,by
      obtain ⟨K,u,_,e⟩ := dolbeault_spec P A c
      exact ⟨K,u,e⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d e
    apply dolbeault_injective P A
    exact congrArg Subtype.val e
  · rintro ⟨z,K,u,e⟩
    refine ⟨cechClass (primitiveCocycle u),Subtype.ext ?_⟩
    exact image_unique (dolbeault_spec P A (cechClass (primitiveCocycle u)))
      ⟨K,u,rfl,e⟩

theorem comparisonEquiv_val (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (c : CechH1 P A) : (comparisonEquiv P A c).val = dolbeault P A c := rfl

def sendPrimitives (T : V →ₗ[ℂ] W) (h : Intertwines A B T)
    (u : Primitives P A F) : Primitives P B (post11 T F) where
  O := u.O
  b i := post T (u.b i)
  regular i s hi := smooth_post h (u.regular i s hi)
  represents i s hi k hk p x ex hp v w L :=
    u.represents i s hi k hk p x ex hp v w (L.comp T)

theorem image_post (T : V →ₗ[ℂ] W) (h : Intertwines A B T)
    {c : CechH1 P A} {z : Dolbeault11 P A} (e : IsDolbeaultImage P A c z) :
    IsDolbeaultImage P B (sendH1 P T h c) (send11 P T h z) := by
  obtain ⟨F,u,rfl,rfl⟩ := e
  refine ⟨post11 T F,sendPrimitives T h u,?_,?_⟩
  · change cechClass (primitiveCocycle (sendPrimitives T h u)) =
      cechClass (sendCech T h (primitiveCocycle u))
    refine cechClass_congr (primitiveCocycle (sendPrimitives T h u))
      (sendCech T h (primitiveCocycle u)) rfl ?_
    intro i j
    exact (post_sub T (u.b i) (u.b j)).symm
  · rfl

theorem dolbeault_natural (P : PrincipalGeometry R S G) (T : V →ₗ[ℂ] W)
    (h : Intertwines A B T) (c : CechH1 P A) :
    dolbeault P B (sendH1 P T h c) = send11 P T h (dolbeault P A c) :=
  image_unique (dolbeault_spec P B _) (image_post T h (dolbeault_spec P A c))

def negPrimitives (u : Primitives P A F) : Primitives P A (-F) where
  O := u.O
  b i := -u.b i
  regular i s hi := smooth_neg (u.regular i s hi)
  represents i s hi := equal11_trans (dbar_neg (u.regular i s hi).2)
    (equal11_neg (u.represents i s hi))

end NzLean.ComplexGeometry.Theorem237
end
