import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction
import NonlinearBKNMorphism.Algebra.LieTheory.ProperCentralImaginaryExponential
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.CartanFactors

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ}

/-- The quotient branches are only germs. Even so, all the lifts of a
nearby point are obtained from a single germ by the finite kernel. -/
theorem properQuotient [IsTopologicalGroup S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q) :
    IsProperMap q := by
  obtain ⟨sur, fin, -, Q, he, dQ, br⟩ := hq
  let _ : Finite q.ker := fin
  have lifts (a b : Torus r × S) (e : q a = q b) :
      ∃ k : q.ker, a * k.val = b := by
    exact ⟨⟨a⁻¹ * b, by
      change q (a⁻¹ * b) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]⟩, mul_inv_cancel_left a b⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨?_,?_,?_⟩
  · have hv : Continuous (torusVec (r := r)) :=
      continuous_pi fun j => Units.continuous_val.comp (continuous_apply j)
    have hc : Continuous (@asPoint r S) :=
      (hv.comp continuous_fst).prodMk continuous_snd
    have hqe : (q : Torus r × S → G) = Q ∘ asPoint := funext fun a => (he a).symm
    rw [hqe]
    exact continuous_iff_continuousAt.mpr fun a => (dQ a).continuousAt.comp hc.continuousAt
  · intro C hC
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨p,hp,dt,ds,hr,-⟩ := br a
    have ht : ContinuousAt (fun y => (p y).1) (q a) := by
      apply continuousAt_pi.mpr
      intro j
      apply Units.isEmbedding_val₀.toIsInducing.continuousAt_iff.mpr
      exact (continuous_apply j).continuousAt.comp dt.continuousAt
    have cp : ContinuousAt p (q a) := ht.prodMk_nhds ds.continuousAt
    have ev : ∀ᶠ y in 𝓝 (q a), ∀ k : q.ker, p y * k.val ∉ C := by
      apply eventually_all.mpr
      intro k
      have ck : ContinuousAt (fun y => p y * k.val) (q a) :=
        cp.mul continuousAt_const
      apply ck (hC.isOpen_compl.mem_nhds ?_)
      change p (q a) * k.val ∉ C
      intro hc
      exact hx ⟨_,hc,by rw [hp, map_mul, MonoidHom.mem_ker.mp k.property, mul_one]⟩
    filter_upwards [hr,ev] with y hy hk
    rintro ⟨b,hb,rfl⟩
    obtain ⟨k,heq⟩ := lifts _ _ hy
    exact hk k (heq.symm ▸ hb)
  · intro x
    obtain ⟨a,rfl⟩ := sur x
    apply Set.Finite.isCompact
    apply (Set.finite_range (fun k : q.ker => a * k.val)).subset
    intro b hb
    exact lifts _ _ (show q b = q a from hb).symm

/-- The product of the unit circles in the central torus. -/
def phases (r : ℕ) : Subgroup (Torus r) where
  carrier := {a | ∀ j, ‖(a j : ℂ)‖ = 1}
  one_mem' j := norm_one
  mul_mem' := by
    intro x y hx hy j
    change ‖(x j : ℂ) * (y j : ℂ)‖ = 1
    rw [norm_mul, hx j, hy j, one_mul]
  inv_mem' := by
    intro x hx j
    change ‖((x j)⁻¹ : ℂˣ).val‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hx j, inv_one]

lemma compactPhases (r : ℕ) : IsCompact (phases r : Set (Torus r)) := by
  let f : (Fin r → Circle) → Torus r := fun a j => Circle.toUnits (a j)
  have cf : Continuous f := by
    apply continuous_pi
    intro j
    apply Units.isEmbedding_val₀.toIsInducing.continuous_iff.mpr
    exact continuous_subtype_val.comp (continuous_apply j)
  have eq : (phases r : Set (Torus r)) = Set.range f := by
    ext x
    constructor
    · intro h
      exact ⟨fun j => ⟨(x j : ℂ),mem_sphere_zero_iff_norm.mpr (h j)⟩,
        funext fun j => Units.ext rfl⟩
    · rintro ⟨a,rfl⟩ j
      exact Circle.norm_coe (a j)
  rw [eq]
  exact isCompact_range cf

lemma phase_of_compact {A : Subgroup (Torus r × S)}
    (hc : IsCompact (A : Set (Torus r × S))) {a : Torus r × S} (ha : a ∈ A) :
    a.1 ∈ phases r := by
  intro j
  let f : Torus r × S → ℝ := fun x => ‖(x.1 j : ℂ)‖
  have cf : Continuous f :=
    (Units.continuous_val.comp ((continuous_apply j).comp continuous_fst)).norm
  obtain ⟨b,hb,hm⟩ := hc.exists_isMaxOn ⟨a,ha⟩ cf.continuousOn
  have hpos : 0 < f b := norm_pos_iff.mpr (b.1 j).ne_zero
  have ub (x : Torus r × S) (hx : x ∈ A) : f x ≤ 1 := by
    have h := hm (A.mul_mem hb hx)
    change ‖(b.1 j : ℂ) * (x.1 j : ℂ)‖ ≤ f b at h
    rw [norm_mul] at h
    exact (mul_le_mul_iff_right₀ hpos).mp (by rw [mul_one];exact h)
  apply le_antisymm (ub a ha)
  have h := ub _ (A.inv_mem ha)
  change ‖((a.1 j)⁻¹ : ℂˣ).val‖ ≤ 1 at h
  rw [Units.val_inv_eq_inv_val, norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.mpr (a.1 j).ne_zero)).mp h

/-- Pullback of L along the map on the semisimple factor. -/
def factorCompact (q : Torus r × S →* G) (L : Subgroup G) : Subgroup S :=
  L.comap (q.comp (MonoidHom.inr (Torus r) S))

/-- Maximal compact subgroups split after lifting to the finite cover.
The semisimple factor need not be connected. -/
theorem liftedCompact [IsTopologicalGroup S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    L.comap q = (phases r).prod (factorCompact q L) ∧
    IsMaximalCompact (factorCompact q L) := by
  let A := L.comap q
  let B := A.map (MonoidHom.snd (Torus r) S)
  have hp := properQuotient q hq
  have hc : IsCompact (A : Set (Torus r × S)) := hp.isCompact_preimage hL.1
  have hb : IsCompact (B : Set S) := hc.image continuous_snd
  have h1 : A ≤ (phases r).prod B := by
    intro a ha
    exact ⟨phase_of_compact hc ha, ⟨a,ha,rfl⟩⟩
  have h2 (D : Subgroup S) (hD : IsCompact (D : Set S)) (hBD : B ≤ D) :
      (phases r).prod D ≤ A := by
    have hLD : L ≤ ((phases r).prod D).map q := by
      intro x hx
      obtain ⟨a,rfl⟩ := hq.1 x
      have ha : a ∈ A := hx
      exact ⟨a,⟨(h1 ha).1,hBD (h1 ha).2⟩,rfl⟩
    have hDL := hL.2 _ (((compactPhases r).prod hD).image hp.continuous) hLD
    exact fun x hx => hDL ⟨x,hx,rfl⟩
  have h3 := h2 B hb le_rfl
  have h4 : factorCompact q L = B := by
    apply le_antisymm
    · exact fun x hx => ⟨(1,x),hx,rfl⟩
    · exact fun x hx => h3 (show ((1 : Torus r),x) ∈ (phases r).prod B from
        ⟨(phases r).one_mem,hx⟩)
  rw [h4]
  refine ⟨le_antisymm h1 h3,hb,?_⟩
  intro D hD hBD x hx
  exact ⟨(1,x),h2 D hD hBD (show ((1 : Torus r),x) ∈ (phases r).prod D from
    ⟨(phases r).one_mem,hx⟩),rfl⟩

/-- Purely imaginary torus velocities are tangent to every maximal
compact subgroup of the quotient. -/
theorem torusLie [IsTopologicalGroup S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L)
    (u : Vec r) (hu : ∀ j, (u j).re = 0) :
    chartD (Vec r) E (torusParam q) 0 u ∈ subgroupLie E G L := by
  refine ⟨torusLine q u,torusLine_generates q hq u,?_⟩
  intro t
  change (torusExp ((t : ℂ) • u), (1 : S)) ∈ L.comap q
  rw [(liftedCompact q hq L hL).1]
  refine ⟨?_,(factorCompact q L).one_mem⟩
  intro j
  change ‖Complex.exp ((t : ℂ) * u j)‖ = 1
  simp [Complex.norm_exp, Complex.mul_re, hu]

theorem torusSpanning [IsTopologicalGroup S]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L) (u : Vec r) :
    ∃ Y ∈ subgroupLie E G L, ∃ A ∈ subgroupLie E G L,
      Complex.I • Y + A = chartD (Vec r) E (torusParam q) 0 u := by
  let a : Vec r := fun j => -Complex.I * (u j).re
  let b : Vec r := fun j => Complex.I * (u j).im
  have ha : ∀ j, (a j).re = 0 := by intro j; simp [a, Complex.mul_re]
  have hb : ∀ j, (b j).re = 0 := by intro j; simp [b, Complex.mul_re]
  have he : Complex.I • a + b = u := by
    funext j
    change Complex.I * (-Complex.I * (u j).re) + Complex.I * (u j).im = u j
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, mul_comm Complex.I,
      Complex.re_add_im]
  refine ⟨_,torusLie q hq L hL a ha,_,torusLie q hq L hL b hb,?_⟩
  rw [← map_smul, ← map_add, he]

theorem centralSpanning
    (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L) {Z : E} (hZ : Z ∈ centralLie E G) :
    ∃ Y ∈ subgroupLie E G L, ∃ A ∈ subgroupLie E G L, Complex.I • Y + A = Z := by
  obtain ⟨hm,-,r,n,S,gs,ts,cs,ht,hs,hmfd,hmS,hiS,hss,q,hq⟩ := hG
  let _ : ContinuousMul S := ⟨hmS.continuous⟩
  let _ : ContinuousInv S := ⟨hiS.continuous⟩
  let _ : IsTopologicalGroup S := ⟨⟩
  obtain ⟨u,rfl⟩ := centralVelocityInTorus hm hmS hss q hq hZ
  exact torusSpanning q hq L hL u

def factorMap (q : Torus r × S →* G) : S →* G :=
  q.comp (MonoidHom.inr (Torus r) S)

lemma factorMap_holomorphic (q : Torus r × S →* G)
    (hq : FiniteCentralQuotient E F q) :
    MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,E) (factorMap q) := by
  obtain ⟨-, -, -, Q, he, hQ, -⟩ := hq
  have eq : (factorMap q : S → G) = Q ∘ (fun s : S => ((1 : Vec r),s)) :=
    funext fun s => (he (1,s)).symm
  rw [eq]
  intro s
  have hc : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,Vec r) (fun _ : S => (1 : Vec r)) s :=
    mdifferentiable_const s
  exact (hQ (1,s)).comp s (hc.prodMk (mdifferentiable_id s))

lemma factorLie (q : Torus r × S →* G)
    (hq : FiniteCentralQuotient E F q) (L : Subgroup G)
    {X : F} (hx : X ∈ subgroupLie F S (factorCompact q L)) :
    chartD F E (factorMap q) 1 X ∈ subgroupLie E G L := by
  obtain ⟨c,⟨dc,hc⟩,hct⟩ := hx
  let g : ℂ →+ Additive G := (factorMap q).toAdditive.comp c
  have he : evalLine g = factorMap q ∘ evalLine c := rfl
  have hm := factorMap_holomorphic q hq
  refine ⟨g,⟨he.symm ▸ hm.comp dc,?_⟩,hct⟩
  have hz : evalLine c 0 = 1 := congrArg Additive.toMul (map_zero c)
  rw [he,← hc]
  unfold chartD
  rw [mfderiv_comp 0 (hm (evalLine c 0)) (dc 0)]
  change chartD F E (factorMap q) (evalLine c 0) (chartD ℂ F (evalLine c) 0 1) = _
  rw [hz]
  rfl

private lemma coordinateExpDerivative (u : Vec r) :
    chartD (Vec r) (Vec r) (fun x : Vec r => fun j => Complex.exp (x j)) 0 u = u := by
  let f : Vec r → Vec r := fun x j => Complex.exp (x j)
  have hf : DifferentiableAt ℂ f 0 := by
    apply differentiableAt_pi.mpr
    intro j
    let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hπ : DifferentiableAt ℂ π 0 := π.differentiableAt
    exact (Complex.hasDerivAt_exp (π 0)).differentiableAt.comp (0 : Vec r) hπ
  change chartD (Vec r) (Vec r) f 0 u = u
  unfold chartD
  rw [mfderiv_eq_fderiv]
  funext j
  let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have h₁ := π.hasFDerivAt.comp (0 : Vec r) hf.hasFDerivAt
  have h₂ := (Complex.hasDerivAt_exp (π 0)).hasFDerivAt.comp (0 : Vec r) π.hasFDerivAt
  have e := DFunLike.congr_fun (h₁.unique h₂) u
  change fderiv ℂ f 0 u j = π u • Complex.exp (π 0) at e
  rw [map_zero, Complex.exp_zero, smul_eq_mul, mul_one] at e
  exact e

/-- Differentiate the branch at 1, then separately differentiate the
central exponential coordinates and the inclusion of the second factor. -/
theorem velocitySplitting
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q) (Z : E) :
    ∃ u : Vec r, ∃ v : F,
      chartD (Vec r) E (torusParam q) 0 u + chartD F E (factorMap q) 1 v = Z := by
  obtain ⟨_, _, _, Q, he, hQ, hb⟩ := hq
  obtain ⟨p, hp'⟩ := hb (1 : Torus r × S)
  unfold QuotientBranch at hp'
  rw [map_one] at hp'
  obtain ⟨hp, ht, hs, hr, hl⟩ := hp'
  let t : G → Vec r := fun x => torusVec (p x).1
  let s : G → S := fun x => (p x).2
  have ht1 : t 1 = 1 := by
    change torusVec (p 1).1 = 1
    rw [hp]
    rfl
  have hs1 : s 1 = 1 := by
    change (p 1).2 = 1
    rw [hp]
    rfl
  have dt : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r) t 1 := ht
  have ds : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s 1 := hs
  have dQ : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (t 1,s 1) := by
    rw [ht1, hs1]
    exact hQ (1 : Torus r × S)
  have hsec : (Q ∘ (fun x : G => (t x,s x))) =ᶠ[𝓝 (1 : G)] id := by
    filter_upwards [hr] with x hx
    exact (he (p x)).trans hx
  have hD : chartD E E (Q ∘ (fun x : G => (t x,s x))) 1 =
      chartD E E (id : G → G) 1 := by
    unfold chartD
    exact hsec.mfderiv_eq
  have h := DFunLike.congr_fun hD Z
  unfold chartD at h
  rw [mfderiv_comp (1 : G) dQ (dt.prodMk ds), mfderiv_prodMk dt ds, mfderiv_id] at h
  change mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (t 1,s 1)
    (chartD E (Vec r) t 1 Z, chartD E F s 1 Z) = Z at h
  rw [ht1, hs1] at h
  let u := chartD E (Vec r) t 1 Z
  let v := chartD E F s 1 Z
  refine ⟨u,v,?_⟩
  have hfac : (factorMap q : S → G) = Q ∘ (fun s : S => ((1 : Vec r),id s)) :=
    funext fun s => (he (1,s)).symm
  have hconst : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,Vec r) (fun _ : S => (1 : Vec r)) 1 :=
    mdifferentiable_const 1
  have hfacD : chartD F E (factorMap q) 1 v =
      mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q ((1 : Vec r), (1 : S)) (0,v) := by
    rw [hfac]
    unfold chartD
    have hd : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q
        ((1 : Vec r), (1 : S)) := hQ (1,1)
    have di : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,F) (id : S → S) 1 :=
      mdifferentiable_id 1
    erw [mfderiv_comp (1 : S) hd (hconst.prodMk di),
        mfderiv_prodMk hconst di, mfderiv_const, mfderiv_id]
    rfl
  let f : Vec r → Vec r := fun x j => Complex.exp (x j)
  have hf : MDifferentiableAt 𝓘(ℂ,Vec r) 𝓘(ℂ,Vec r) f 0 := by
    rw [mdifferentiableAt_iff_differentiableAt]
    apply differentiableAt_pi.mpr
    intro j
    let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hπ : DifferentiableAt ℂ π 0 := π.differentiableAt
    exact (Complex.hasDerivAt_exp (π 0)).differentiableAt.comp (0 : Vec r) hπ
  have hf0 : f 0 = 1 := by
    funext j
    exact Complex.exp_zero
  have hk : MDifferentiableAt 𝓘(ℂ,Vec r) 𝓘(ℂ,F) (fun _ : Vec r => (1 : S)) 0 :=
    mdifferentiable_const 0
  have dQ' : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (f 0, (1 : S)) := by
    rw [hf0]
    exact hQ (1 : Torus r × S)
  have ep : torusParam q = Q ∘ (fun x : Vec r => (f x, (1 : S))) := by
    funext x
    exact (he (torusExp x,1)).symm
  have df : chartD (Vec r) (Vec r) f 0 u = u := coordinateExpDerivative u
  have htorD : chartD (Vec r) E (torusParam q) 0 u =
      mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q ((1 : Vec r), (1 : S)) (u,0) := by
    rw [ep]
    unfold chartD
    rw [mfderiv_comp (0 : Vec r) dQ' (hf.prodMk hk), mfderiv_prodMk hf hk]
    change mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (f 0, (1 : S))
      (chartD (Vec r) (Vec r) f 0 u,
        mfderiv 𝓘(ℂ,Vec r) 𝓘(ℂ,F) (fun _ : Vec r => (1 : S)) 0 u) =
      mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q ((1 : Vec r), (1 : S)) (u,0)
    rw [hf0, df, mfderiv_const]
    rfl
  rw [htorD,hfacD]
  let D : Vec r × F →L[ℂ] E :=
    mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q ((1 : Vec r), (1 : S))
  change D (u,0) + D (0,v) = Z
  have hspl : ((u, (0 : F)) + ((0 : Vec r),v)) = (u,v) := by simp
  rw [← map_add, hspl]
  exact h


open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

section Lift
variable {P G : Type*} [Group P] [Group G]

private lemma lineAdd (c : ℂ →+ Additive G) (x y : ℂ) :
    evalLine c (x+y) = evalLine c x * evalLine c y :=
  congrArg Additive.toMul (map_add c x y)

private lemma lineZero (c : ℂ →+ Additive G) :
    evalLine c 0 = 1 := congrArg Additive.toMul (map_zero c)

private lemma linePow (c : ℂ →+ Additive G) (x : ℂ) (n : ℕ) :
    evalLine c ((n : ℂ)*x) = evalLine c x ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,lineZero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,lineAdd,ih,pow_succ]

/-- Lifts of the same element agree after raising to the kernel order. -/
private lemma eqPowers (q : P →* G)
    (cent : ∀ k : P, q k = 1 → ∀ x : P, k * x = x * k)
    {a b : P} (heq : q a = q b) : a ^ Nat.card q.ker = b ^ Nat.card q.ker := by
  let k : q.ker := ⟨a * b⁻¹,by
    change q (a * b⁻¹) = 1
    rw [map_mul, map_inv, heq, mul_inv_cancel]⟩
  have hk : k.val ^ Nat.card q.ker = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := k))
  have hc : Commute k.val b := cent _ (MonoidHom.mem_ker.mp k.property) b
  have e : a = k.val * b := (inv_mul_cancel_right a b).symm
  rw [e,hc.mul_pow,hk,one_mul]

/-- All lifts of points on a divisible one-parameter subgroup commute.
This is an algebraic claim and involves no continuity of the choices. -/
private lemma commuteLifts (q : P →* G) (sur : Function.Surjective q)
    (fin : Finite q.ker) (cent : ∀ k : P, q k = 1 → ∀ x : P, k * x = x * k)
    (c : ℂ →+ Additive G) (x y : ℂ) {a b : P}
    (ha : q a = evalLine c x) (hb : q b = evalLine c y) : Commute a b := by
  let _ : Finite q.ker := fin
  let n := Nat.card q.ker
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  obtain ⟨u,hu⟩ := sur (evalLine c (x / n))
  have hu' : q (u ^ n) = q a := by
    rw [map_pow, hu, ← linePow, mul_div_cancel₀ _ hn, ha]
  have e : q (b*u*b⁻¹) = q u := by
    rw [map_mul,map_mul,map_inv,hb,hu,← lineAdd,add_comm,lineAdd,mul_inv_cancel_right]
  have ep : b * u ^ n = u ^ n * b := by
    have hh : (b*u*b⁻¹)^n = u^n := eqPowers q cent e
    rw [conj_pow] at hh
    exact mul_inv_eq_iff_eq_mul.mp hh
  let k := a * (u^n)⁻¹
  have hk : q k = 1 := by unfold k; rw [map_mul, map_inv, hu',mul_inv_cancel]
  have h : a = k * u ^ n := (inv_mul_cancel_right a _).symm
  change a * b = b * a
  rw [h,mul_assoc,← ep,← mul_assoc,cent k hk b,mul_assoc]

/-- A holomorphic line in the quotient has a global multiplicative lift.
Continuity at zero is established separately from a local inverse. -/
private lemma liftFormula (q : P →* G) (sur : Function.Surjective q)
    (fin : Finite q.ker) (cent : ∀ k : P, q k = 1 → ∀ x : P, k * x = x * k)
    (c : ℂ →+ Additive G) (s : G → P) (hs : Function.RightInverse s q) :
    ∃ d : ℂ →+ Additive P, (∀ z, q (evalLine d z) = evalLine c z) ∧
    ∀ z, evalLine d z = s (evalLine c (z / (Nat.card q.ker : ℂ))) ^ Nat.card q.ker := by
  let _ : Finite q.ker := fin
  let n := Nat.card q.ker
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  let u : ℂ → P := fun z => s (evalLine c (z / (n : ℂ)))
  have hu (z : ℂ) : q (u z) = evalLine c (z/n) := hs _
  have h0 : u 0 ^ n = 1 := by
    have h : q (u 0) = q 1 := by rw [hu, zero_div, lineZero, map_one]
    exact (eqPowers q cent h).trans (one_pow _)
  have hadd (x y : ℂ) : u (x + y) ^ n = u x ^ n * u y ^ n := by
    have e : q (u (x + y)) = q (u x * u y) := by
      rw [map_mul, hu, hu, hu, add_div, lineAdd]
    have hc := commuteLifts q sur fin cent c _ _ (hu x) (hu y)
    exact (eqPowers q cent e).trans (hc.mul_pow n)
  let d : ℂ →+ Additive P :=
    { toFun := fun z => Additive.ofMul (u z ^ n)
      map_zero' := congrArg Additive.ofMul h0
      map_add' := fun x y => congrArg Additive.ofMul (hadd x y) }
  refine ⟨d, ?_, fun _ => rfl⟩
  intro z
  change q (u z ^ n) = _
  rw [map_pow, hu, ← linePow, mul_div_cancel₀ _ hn]

end Lift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ}

private lemma holomorphicLine (hm : HolMul F S) (d : ℂ →+ Additive S)
    (h : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) (evalLine d) 0) :
    MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,F) (evalLine d) := by
  intro z
  let shift : ℂ → ℂ := fun x => x-z
  have hz : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) shift z :=
    mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.sub_const _)
  have hh : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) (evalLine d) (shift z) := by
    unfold shift
    rw [sub_self]; exact h
  have hc : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) (fun _ : ℂ => evalLine d z) z :=
    mdifferentiableAt_const
  have he : evalLine d = (fun x : S × S => x.1 * x.2) ∘
      (fun x : ℂ => (evalLine d (x-z),evalLine d z)) := by
    funext x
    change _ = evalLine d (x-z) * evalLine d z
    rw [← lineAdd, sub_add_cancel]
  rw [he]
  have hr : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,F) (evalLine d ∘ shift) z :=
    hh.comp z hz
  exact (hm _).comp z (hr.prodMk hc)

/-- A line in the quotient lifts to a line whose second component is
holomorphic. The germ of this component is read off in the given branch. -/
private lemma liftToBranch [IsTopologicalGroup S] (hm : HolMul F S)
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (Q : Vec r × S → G) (p : G → Torus r × S)
    (he : ∀ a : Torus r × S, Q (asPoint a) = q a)
    (hp : p 1 = 1)
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r)
      (fun x : G => torusVec (p x).1) 1)
    (hs : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun x : G => (p x).2) 1)
    (hr : ∀ᶠ x in 𝓝 (1 : G), q (p x) = x)
    (hl : ∀ᶠ y in 𝓝 (asPoint (1 : Torus r × S)), asPoint (p (Q y)) = y)
    (c : ℂ →+ Additive G) (hc : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (evalLine c)) :
    ∃ d : ℂ →+ Additive (Torus r × S),
      (∀ z, q (evalLine d z) = evalLine c z) ∧
      (fun z => (evalLine d z).2) =ᶠ[𝓝 0] ((fun x => (p x).2) ∘ evalLine c) ∧
      MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,F) (fun z => (evalLine d z).2) := by
  let n := Nat.card q.ker
  let s := Function.surjInv hq.1
  have hsq : Function.RightInverse s q := Function.surjInv_eq hq.1
  obtain ⟨d,hd,hform⟩ := liftFormula q hq.1 hq.2.1 hq.2.2.1 c s hsq
  have cp : ContinuousAt p 1 := by
    have ht' : ContinuousAt (fun y => (p y).1) 1 := by
      apply continuousAt_pi.mpr
      intro j
      apply Units.isEmbedding_val₀.toIsInducing.continuousAt_iff.mpr
      exact (continuous_apply j).continuousAt.comp ht.continuousAt
    exact ht'.prodMk_nhds hs.continuousAt
  have lim : Tendsto (fun z : ℂ => evalLine c (z / (n : ℂ))) (𝓝 0) (𝓝 1) := by
    have hh : ContinuousAt (fun z : ℂ => evalLine c (z / (n : ℂ))) 0 :=
      (hc _).continuousAt.comp (continuousAt_id.div_const _)
    simpa only [zero_div,lineZero] using hh.tendsto
  have lim' : Tendsto (evalLine d) (𝓝 0) (𝓝 1) := by
    have hlim := (cp.tendsto.comp lim).pow n
    rw [hp,one_pow] at hlim
    apply hlim.congr'
    filter_upwards [lim.eventually hr] with z hz
    rw [hform]
    exact eqPowers q hq.2.2.1 (hz.trans (hsq _).symm)
  have hpt : Continuous (@asPoint r S) :=
    ((continuous_pi fun j => Units.continuous_val.comp (continuous_apply j)).comp
      continuous_fst).prodMk continuous_snd
  have hh : (fun z => (evalLine d z).2) =ᶠ[𝓝 0] ((fun x => (p x).2) ∘ evalLine c) := by
    filter_upwards [((hpt.tendsto _).comp lim').eventually hl] with z hz
    change asPoint (p (Q (asPoint (evalLine d z)))) = asPoint (evalLine d z) at hz
    rw [he,hd] at hz
    exact (congrArg Prod.snd hz).symm
  refine ⟨d,hd,hh,?_⟩
  let b : ℂ →+ Additive S := (MonoidHom.snd (Torus r) S).toAdditive.comp d
  have hg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun x : G => (p x).2)
      (evalLine c 0) := by rw [lineZero]; exact hs
  exact holomorphicLine hm b ((hg.comp 0 (hc 0)).congr_of_eventuallyEq hh)

/-- The differential of projection to the second factor is a left inverse
of the differential of its inclusion. It sends compact tangent vectors
to compact tangent vectors. -/
theorem compactProjection [IsTopologicalGroup S] (hm : HolMul F S)
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    ∃ D : E →L[ℂ] F,
      (∀ v : F, D (chartD F E (factorMap q) 1 v) = v) ∧
      ∀ Z ∈ subgroupLie E G L, D Z ∈ subgroupLie F S (factorCompact q L) := by
  obtain ⟨Q, he, _, hb⟩ := hq.2.2.2
  obtain ⟨p, hp'⟩ := hb (1 : Torus r × S)
  unfold QuotientBranch at hp'
  rw [map_one] at hp'
  obtain ⟨hp,ht,hs,hr,hl⟩ := hp'
  let b : G → S := fun x => (p x).2
  have db : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b 1 := hs
  refine ⟨chartD E F b 1, ?_, ?_⟩
  · intro v
    have lim : Tendsto (fun x : S => ((1 : Vec r),x)) (𝓝 1)
        (𝓝 (asPoint (1 : Torus r × S))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hgerm : b ∘ factorMap q =ᶠ[𝓝 (1 : S)] id := by
      filter_upwards [lim.eventually hl] with x hx
      change asPoint (p (Q (asPoint ((1 : Torus r),x)))) = asPoint ((1 : Torus r),x) at hx
      rw [he] at hx
      exact congrArg Prod.snd hx
    have d' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b (factorMap q 1) := by rw [map_one]; exact db
    have hD : chartD F F (b ∘ factorMap q) 1 = chartD F F (id : S → S) 1 := by
      unfold chartD
      exact hgerm.mfderiv_eq
    have h := DFunLike.congr_fun hD v
    unfold chartD at h
    rw [mfderiv_comp 1 d' (factorMap_holomorphic q hq 1),mfderiv_id] at h
    change chartD E F b (factorMap q 1) (chartD F E (factorMap q) 1 v) = v at h
    rw [map_one] at h
    exact h
  · rintro Z ⟨c,⟨dc,hc⟩,hct⟩
    obtain ⟨d,hd,hg,hol⟩ := liftToBranch hm q hq Q p he hp ht hs hr hl c dc
    let e : ℂ →+ Additive S := (MonoidHom.snd (Torus r) S).toAdditive.comp d
    refine ⟨e,⟨hol,?_⟩,?_⟩
    · have hD : chartD ℂ F (evalLine e) 0 = chartD ℂ F (b ∘ evalLine c) 0 := by
        unfold chartD
        exact hg.mfderiv_eq
      have db' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b (evalLine c 0) := by
        rw [lineZero]; exact db
      rw [hD, ← hc]
      unfold chartD
      rw [mfderiv_comp 0 db' (dc 0)]
      change chartD E F b (evalLine c 0) (chartD ℂ E (evalLine c) 0 1) = _
      rw [lineZero]
      rfl
    · intro t
      have hm' : evalLine d (t : ℂ) ∈ L.comap q := by
        change q _ ∈ L
        rw [hd]
        exact hct t
      rw [(liftedCompact q hq L hL).1] at hm'
      exact hm'.2

theorem projectSpanning [IsTopologicalGroup S] (hm : HolMul F S)
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L) (h : CompactSpans E L) :
    CompactSpans F (factorCompact q L) := by
  obtain ⟨D,hD,carry⟩ := compactProjection hm q hq L hL
  intro v
  obtain ⟨Y,hY,A,hA,e⟩ := h (chartD F E (factorMap q) 1 v)
  refine ⟨D Y,carry _ hY,D A,carry _ hA,?_⟩
  rw [← map_smul, ← map_add,e,hD]

section Spanning

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]

theorem descendSpanning [IsTopologicalGroup S]
    (hG : IsComplexReductive E G)
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L)
    (h : CompactSpans F (factorCompact q L)) : CompactSpans E L := by
  obtain ⟨c,hc,-⟩ := cartanExpChart hG
  have add {x y : E} (hx : x ∈ subgroupLie E G L) (hy : y ∈ subgroupLie E G L) :
      x + y ∈ subgroupLie E G L := by
    rw [← cartanCompactLieCoe hG c hc L hL.1] at hx hy ⊢
    exact (compactLie c L hL.1).add_mem hx hy
  intro Z
  obtain ⟨u,v,hZ⟩ := velocitySplitting q hq Z
  obtain ⟨Y,hY,A,hA,e⟩ := torusSpanning q hq L hL u
  obtain ⟨B,hB,C,hC,e'⟩ := h v
  refine ⟨_,add hY (factorLie q hq L hB),_,add hA (factorLie q hq L hC),?_⟩
  rw [smul_add,add_add_add_comm,e,← map_smul,← map_add,e',hZ]

/-- Exact descent and reflection of the spanning condition through a
finite central product with a complex torus. The factor may be disconnected. -/
theorem cartanSpanningForCentralQuotient
    [IsTopologicalGroup S] (hm : HolMul F S)
    (hG : IsComplexReductive E G)
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsMaximalCompact L) :
    IsProperMap q ∧
    L.comap q = (phases r).prod (factorCompact q L) ∧
    IsMaximalCompact (factorCompact q L) ∧
    (CompactSpans E L ↔ CompactSpans F (factorCompact q L)) := by
  obtain ⟨h1,h2⟩ := liftedCompact q hq L hL
  exact ⟨properQuotient q hq,h1,h2,projectSpanning hm q hq L hL,descendSpanning hG q hq L hL⟩

end Spanning

section SemisimpleReduction
universe u
variable {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [SecondCountableTopology G₁] [ConnectedSpace G₁] [ChartedSpace E G₁]
    [IsManifold 𝓘(ℂ,E) ∞ G₁]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- Apply the equivalence directly to the finite central presentation
provided by reductivity. No real form is supplied as input. -/
theorem semisimpleReduction (hG : IsComplexReductive E G₁)
    (L : Subgroup G₁) (hL : IsMaximalCompact L) :
    ∃ (r n : ℕ) (S : Type u) (gs : Group S) (ts : TopologicalSpace S),
      letI : Group S := gs
      letI : TopologicalSpace S := ts
      ∃ cs : ChartedSpace (Vec n) S,
        letI : ChartedSpace (Vec n) S := cs
        T2Space S ∧ SecondCountableTopology S ∧
        IsManifold 𝓘(ℂ,Vec n) ∞ S ∧ HolMul (Vec n) S ∧
        MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹) ∧
        Semisimple (Vec n) S ∧
        ∃ q : Torus r × S →* G₁, FiniteCentralQuotient E (Vec n) q ∧
          IsProperMap q ∧
          L.comap q = (phases r).prod (factorCompact q L) ∧
          IsMaximalCompact (factorCompact q L) ∧
          (CompactSpans E L ↔ CompactSpans (Vec n) (factorCompact q L)) := by
  obtain ⟨r,n,S,gs,ts,cs,ht,hs,hmfd,hmS,hiS,hss,q,hq⟩ := hG.2.2
  let _ : ContinuousMul G₁ := ⟨hG.1.continuous⟩
  let _ : ContinuousInv G₁ := ⟨hG.2.1.continuous⟩
  let _ : IsTopologicalGroup G₁ := ⟨⟩
  let _ : ContinuousMul S := ⟨hmS.continuous⟩
  let _ : ContinuousInv S := ⟨hiS.continuous⟩
  let _ : IsTopologicalGroup S := ⟨⟩
  exact ⟨r,n,S,gs,ts,cs,ht,hs,hmfd,hmS,hiS,hss,q,hq,
    cartanSpanningForCentralQuotient hmS hG q hq L hL⟩

end SemisimpleReduction
end ComplexFiberBundle.Algebra.LieGroups.CartanFactors
end
