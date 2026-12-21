import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormPolarRetraction
import NonlinearBKNMorphism.Algebra.LieTheory.CoveringRetractionAndTorusProduct
import Mathlib.Tactic.Choose

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
We lift the polar homotopy using the local sheets of the adjoint map.
The parameter space of the covering is allowed to be a subset of an
operator space. The final homotopy uses the radial maps on the torus.
-/

noncomputable section
open Set Filter Topology unitInterval
open scoped Manifold ContDiff
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open NzLean.Algebra.CoveringRetractionAndTorusProduct

namespace ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

private theorem intervalConstancy (p : I → Prop) (h0 : p 0)
    (h : ∀ t, ∀ᶠ s in 𝓝 t, p s ↔ p t) : ∀ t, p t := by
  let D : Set I := {t | p t}
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (h t).mono fun _ he => he.mpr ht
  have hc : IsClosed D := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (h t).mono fun _ he hp => ht (he.mp hp)
  have hd : IsClopen D := by constructor <;> assumption
  have he : D = univ := hd.eq_univ ⟨0, h0⟩
  intro t
  change t ∈ D
  rw [he]
  exact mem_univ _

section Paths
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [TopologicalSpace M]

private def CanLift (p : G → M) (f : G × I → M) (x : G) (t : I) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ L : G × I → G, ContinuousOn L (Prod.fst ⁻¹' U) ∧
    ∀ y ∈ U, L (y,0) = y ∧ ∀ s : I, s ≤ t → p (L (y,s)) = f (y,s)

private theorem extendLift [Monoid M] (p : G →* M) (f : G × I → M)
    (hf : Continuous f) (x : G) (r q : I) (hrq : r ≤ q)
    (h : CanLift p f x r) (U : Set G) (hU : U ∈ 𝓝 x)
    (W : Set M) (sheet : M → G) (hc : ContinuousOn sheet W)
    (hSheet : ∀ a ∈ W, p (sheet a) = a)
    (hw : ∀ y ∈ U, ∀ s : I, r ≤ s → s ≤ q → f (y,s) ∈ W) :
    CanLift p f x q := by
  obtain ⟨V,hV,L,hL,hl⟩ := h
  let D : Set (G × I) := Prod.fst ⁻¹' (U ∩ V)
  have cs (b : G × I → I) (cb : Continuous b)
      (hb : ∀ z, r ≤ b z ∧ b z ≤ q) :
      ContinuousOn (fun z => sheet (f (z.1,b z))) D := by
    refine hc.comp (hf.comp (continuous_fst.prodMk cb)).continuousOn ?_
    intro z hz
    exact hw z.1 hz.1 _ (hb z).1 (hb z).2
  have ca : ContinuousOn (fun z : G × I => L (z.1,min z.2 r)) D := by
    refine hL.comp (continuous_fst.prodMk (continuous_snd.min continuous_const)).continuousOn ?_
    intro z hz
    exact hz.2
  have cb := cs (fun _ => r) continuous_const (fun _ => ⟨le_rfl,hrq⟩)
  have cc := cs (fun z => max r (min z.2 q))
    (continuous_const.max (continuous_snd.min continuous_const))
    (fun z => ⟨le_max_left _ _, max_le hrq (min_le_right _ _)⟩)
  let g : G × I → G := fun z => L (z.1,min z.2 r) *
    (sheet (f (z.1,r)))⁻¹ * sheet (f (z.1,max r (min z.2 q)))
  have old (y : G) (s : I) (hs : s ≤ r) : g (y,s) = L (y,s) := by
    dsimp only [g]
    rw [min_eq_left hs, min_eq_left (hs.trans hrq), max_eq_left hs,
      mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨U ∩ V, inter_mem hU hV, g, (ca.mul cb.inv).mul cc, ?_⟩
  intro y hy
  refine ⟨(old y 0 r.2.1).trans (hl y hy.2).1, ?_⟩
  intro s hs
  rcases le_total s r with hsr | hrs
  · rw [old y s hsr]
    exact (hl y hy.2).2 s hsr
  · have he : p (L (y,r)) = p (sheet (f (y,r))) :=
      ((hl y hy.2).2 r le_rfl).trans (hSheet _ (hw y hy.1 r le_rfl hrq)).symm
    dsimp only [g]
    rw [min_eq_right hrs, min_eq_left hs, max_eq_right hrs,
      map_mul, map_mul, he, ← map_mul, mul_inv_cancel, map_one, one_mul]
    exact hSheet _ (hw y hy.1 s hrs hs)

private theorem liftNear [Monoid M] (p : G →* M) (f : G × I → M)
    (hf : Continuous f) (h0 : ∀ y, f (y,0) = p y) (x : G)
    (hs : ∀ t : I, ∃ W : Set M, ∃ sheet : M → G, ContinuousOn sheet W ∧
      (∀ a ∈ W, p (sheet a) = a) ∧ ∀ᶠ z in 𝓝 (x,t), f z ∈ W) :
    CanLift p f x 1 := by
  refine intervalConstancy (CanLift p f x) ?_ ?_ 1
  · refine ⟨univ, univ_mem, Prod.fst, continuous_fst.continuousOn, ?_⟩
    intro y _
    refine ⟨rfl, ?_⟩
    intro s hs'
    have he : s = 0 := le_antisymm hs' s.2.1
    subst s
    exact (h0 y).symm
  · intro t
    obtain ⟨W,sheet,hc,hSheet,hw⟩ := hs t
    have hm : f ⁻¹' W ∈ 𝓝 (x,t) := hw
    rw [nhds_prod_eq] at hm
    obtain ⟨U,hU,T,hT,hUT⟩ := Filter.mem_prod_iff.mp hm
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hT
    have move (r q : I) (hr : dist r t < ε) (hq : dist q t < ε)
        (h : CanLift p f x r) : CanLift p f x q := by
      rcases le_total q r with hqr | hrq
      · obtain ⟨V,hV,L,hL,hl⟩ := h
        exact ⟨V,hV,L,hL,fun y hy => ⟨(hl y hy).1,
          fun s hsq => (hl y hy).2 s (hsq.trans hqr)⟩⟩
      refine extendLift p f hf x r q hrq h U hU W sheet hc hSheet ?_
      intro y hy s hrs hsq
      have hd : dist s t < ε := by
        change dist (s : ℝ) (t : ℝ) < ε
        change dist (r : ℝ) (t : ℝ) < ε at hr
        change dist (q : ℝ) (t : ℝ) < ε at hq
        rw [Real.dist_eq, abs_lt] at hr hq ⊢
        have hrs' : (r : ℝ) ≤ (s : ℝ) := hrs
        have hsq' : (s : ℝ) ≤ (q : ℝ) := hsq
        exact ⟨lt_of_lt_of_le hr.1 (sub_le_sub hrs' (le_refl (t : ℝ))),
          lt_of_le_of_lt (sub_le_sub hsq' (le_refl (t : ℝ))) hq.2⟩
      exact hUT ⟨hy,hball hd⟩
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs'
    have ht : dist t t < ε := by simpa only [dist_self] using hε
    exact ⟨move s t hs' ht, move t s ht hs'⟩

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

private theorem uniquePath (p : G →* Op E) (A : Set (Op E))
    (hr : range p = A) (hs : CoveringSheets p A)
    (a b : I → G) (ha : Continuous a) (hb : Continuous b)
    (h0 : a 0 = b 0) (he : ∀ t, p (a t) = p (b t)) :
    ∀ t, a t = b t := by
  refine intervalConstancy (fun t => a t = b t) h0 ?_
  intro t
  have ht : p (a t) ∈ A := by rw [← hr]; exact ⟨_,rfl⟩
  obtain ⟨W,_,_,U,sheet,h,hu⟩ := hs.2 _ ht
  obtain ⟨haU,hao,_,_,hainv,_⟩ := h (a t) rfl
  obtain ⟨hbU,hbo,_,_,_,_⟩ := h (b t) (he t).symm
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hao.mem_nhds haU),
    hb.continuousAt.preimage_mem_nhds (hbo.mem_nhds hbU)] with s has hbs
  constructor
  · intro hab
    have hm := (hainv _ has).1.1
    exact (hu _ hm).unique ⟨rfl,has⟩ ⟨(he t).symm,by rw [hab]; exact hbs⟩
  · intro hab
    have hbs' : b s ∈ U (a t) := by rw [hab]; exact hbs
    exact (hainv _ has).2.symm.trans
      ((congrArg (sheet (a t)) (he s)).trans (hainv _ hbs').2)

/-- The torus factor is written as a subgroup of the coordinatewise units. -/
def RetractsWithTori {X : Type*} [Group X] [TopologicalSpace X]
    (P : Subgroup X) : Prop :=
  ∃ L : C(X × I,X), IsStrongDeformation (↑P) L ∧
    ∀ r : ℕ, IsStrongDeformation (↑((unitTorus r).prod P)) (productHomotopy r L) ∧
      ∀ Z : Subgroup ((Fin r → ℂˣ) × X), Finite Z →
        Z ≤ Subgroup.center _ → Z ≤ (unitTorus r).prod P

private theorem addTori {X : Type*} [Group X] [TopologicalSpace X]
    (P : Subgroup X) (hZ : Subgroup.center X ≤ P)
    (L : C(X × I,X)) (h : IsStrongDeformation (↑P) L) :
    RetractsWithTori P := by
  refine ⟨L,h,?_⟩
  intro r
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro p
      apply Prod.ext
      · funext i
        apply Units.ext
        change Real.exp (-(0 : ℝ) * Real.log ‖(p.1 i : ℂ)‖) •
          (p.1 i : ℂ) = (p.1 i : ℂ)
        rw [neg_zero,zero_mul,Real.exp_zero,one_smul]
      · exact h.1 p.2
    · intro p
      refine ⟨?_,h.2.1 p.2⟩
      intro i
      change ‖Real.exp (-(1 : ℝ) * Real.log ‖(p.1 i : ℂ)‖) •
        (p.1 i : ℂ)‖ = 1
      have hn := norm_pos_iff.mpr (p.1 i).ne_zero
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        neg_one_mul,Real.exp_neg,Real.exp_log hn,inv_mul_cancel₀ hn.ne']
    · intro p hp t
      apply Prod.ext
      · funext i
        apply Units.ext
        change Real.exp (-(t : ℝ) * Real.log ‖(p.1 i : ℂ)‖) •
          (p.1 i : ℂ) = (p.1 i : ℂ)
        have hi : ‖(p.1 i : ℂ)‖ = 1 := hp.1 i
        rw [hi,Real.log_one,mul_zero,Real.exp_zero,one_smul]
      · exact h.2.2 _ hp.2 t
  · intro Z hz hc p hp
    letI : Finite Z := hz
    refine ⟨?_,hZ ?_⟩
    · intro i
      let y : Z := ⟨p,hp⟩
      let χ : Z →* ℂ :=
        { toFun := fun z => (z.val.1 i : ℂ)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have he : χ y ^ orderOf y = 1 := by
        rw [← map_pow,pow_orderOf_eq_one,map_one]
      have hl := congrArg (fun z : ℂ => Real.log ‖z‖) he
      change Real.log ‖χ y ^ orderOf y‖ = Real.log ‖(1 : ℂ)‖ at hl
      rw [norm_pow,norm_one,Real.log_pow,Real.log_one] at hl
      have hlog : Real.log ‖(p.1 i : ℂ)‖ = 0 :=
        (mul_eq_zero.mp hl).resolve_left (Nat.cast_ne_zero.mpr (orderOf_pos y).ne')
      change ‖(p.1 i : ℂ)‖ = 1
      rw [← Real.exp_log (norm_pos_iff.mpr (p.1 i).ne_zero),hlog,Real.exp_zero]
    · apply Subgroup.mem_center_iff.mpr
      intro g
      exact congrArg Prod.snd ((Subgroup.mem_center_iff.mp (hc hp)) (1,g))

/-- Lift over an operator-valued covering without choosing an atlas on its image. -/
theorem liftPolarWithTori [IsTopologicalGroup G] [ConnectedSpace G]
    (p : G →* Op E) (A K : Set (Op E)) (hr : range p = A)
    (hs : CoveringSheets p A) (P : Subgroup G)
    (hp : ∀ g, g ∈ P ↔ p g ∈ K) (hz : Subgroup.center G ≤ P)
    {R : ↥A → I → Op E} (hR : StrongDeformation A K R) :
    ConnectedSpace P ∧ RetractsWithTori P := by
  classical
  obtain ⟨_,hc,hm,h0,h1,hfix⟩ := hR
  have ha (g : G) : p g ∈ A := by rw [← hr]; exact ⟨g,rfl⟩
  let π : G → ↥A := fun g => ⟨p g,ha g⟩
  have cπ : Continuous π := hs.1.subtype_mk ha
  let f : G × I → Op E := fun z => R (π z.1) z.2
  have cf : Continuous f := hc.comp ((cπ.comp continuous_fst).prodMk continuous_snd)
  have hf (z : G × I) : f z ∈ A := hm _ _
  have f0 (g : G) : f (g,0) = p g := h0 (π g)
  have near (x : G) : CanLift p f x 1 := by
    refine liftNear p f cf f0 x ?_
    intro t
    obtain ⟨W,ho,ht,U,sheet,h,_⟩ := hs.2 _ (hf (x,t))
    have hi : f (x,t) ∈ range p := by rw [hr]; exact hf _
    obtain ⟨g,hg⟩ := hi
    obtain ⟨_,_,cs,_,_,hs'⟩ := h g hg
    refine ⟨W ∩ A,sheet g,cs,fun a h' => (hs' a h').2,?_⟩
    filter_upwards [cf.continuousAt.preimage_mem_nhds (ho.mem_nhds ht)] with z hz'
    exact ⟨hz',hf z⟩
  unfold CanLift at near
  choose D hD L hL hl using near
  have own (x : G) : x ∈ D x := mem_of_mem_nhds (hD x)
  have path (x y : G) (hy : y ∈ D x) : Continuous (fun t => L x (y,t)) := by
    apply continuousOn_univ.mp
    refine (hL x).comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro t _
    exact hy
  have agree (x y : G) (hy : y ∈ D x) (t : I) : L x (y,t) = L y (y,t) := by
    refine uniquePath p A hr hs (fun s => L x (y,s)) (fun s => L y (y,s))
      (path x y hy) (path y y (own y)) ?_ ?_ t
    · exact (hl x y hy).1.trans (hl y y (own y)).1.symm
    · intro s
      exact ((hl x y hy).2 s s.2.2).trans ((hl y y (own y)).2 s s.2.2).symm
  have cl : Continuous (fun z : G × I => L z.1 z) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,t⟩
    have hn : (Prod.fst ⁻¹' D x : Set (G × I)) ∈ 𝓝 (x,t) :=
      continuous_fst.continuousAt.preimage_mem_nhds (hD x)
    have ht : Tendsto (L x) (𝓝 (x,t)) (𝓝 (L x (x,t))) :=
      (hL x).continuousAt hn
    apply ht.congr'
    filter_upwards [hn] with z hz'
    exact agree x z.1 hz' z.2
  let M : C(G × I,G) := ⟨fun z => L z.1 z,cl⟩
  have hM : IsStrongDeformation (↑P) M := by
    refine ⟨fun x => (hl x x (own x)).1,?_,?_⟩
    · intro x
      apply (hp _).mpr
      change p (L x (x,1)) ∈ K
      rw [(hl x x (own x)).2 1 le_rfl]
      exact h1 (π x)
    · intro x hx t
      refine uniquePath p A hr hs (fun s => L x (x,s)) (fun _ => x)
        (path x x (own x)) continuous_const (hl x x (own x)).1 ?_ t
      intro s
      exact ((hl x x (own x)).2 s s.2.2).trans (hfix (π x) ((hp x).mp hx) s)
  refine ⟨?_,addTori P hz M hM⟩
  have he : range (fun x => M (x,1)) = (P : Set G) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact hM.2.1 y
    · intro hx
      exact ⟨x,hM.2.2 x hx 1⟩
  have hP : IsConnected (P : Set G) := by
    have c : Continuous (fun x : G => M (x,1)) :=
      M.continuous.comp (continuous_id.prodMk continuous_const)
    rw [← he]
    exact isConnected_range c
  exact isConnected_iff_connectedSpace.mp hP

end ComplexFiberBundle.Algebra.LieGroups.CompactIntegration
end