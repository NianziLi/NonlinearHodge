import ComplexFiberBundle.Algebra.LieGroups.RegularPolynomialLocus
import ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedLocalIsomorphismLift

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology
open NzLean.HolomorphicConnections.SimplyConnectedLocalIsomorphismLift

namespace ComplexFiberBundle.Algebra.LieGroups

open PolynomialLocus

/- Li and Sheng, arXiv 2602.13838v3, Nonlinear Riemann–Hilbert correspondence,
proof of Lemma 3.23 near line 1455. This is the proper local biholomorphism
used in the finite covering kernel argument. The holomorphic inverse germs
use the convention of SimplyConnectedLocalIsomorphismLift. -/

set_option maxHeartbeats 2400000

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {H : Type*} [TopologicalSpace H] [ChartedSpace E H]

/- In a chart at F x, the chain rule makes the differential of the
coordinate expression of F injective. Equality of dimensions gives a
linear equivalence, to which the complex inverse function theorem applies. -/
private lemma inverseGermOfComposite
    (hdim : Module.finrank ℂ E = n) (F : Space n → H) (p : H → Space n)
    (hF : ContMDiff 𝓘(ℂ,Space n) 𝓘(ℂ,E) ⊤ F)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,Space n) ⊤ p)
    (x : Space n) (hinj : Injective (fderiv ℂ (p ∘ F) x)) :
    HasHolomorphicInverseAt (Space n) E F x := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let a := chartAt E (F x)
  have ax : F x ∈ a.source := mem_chart_source E (F x)
  let f : Space n → E := a ∘ F
  let g : E → Space n := p ∘ a.symm
  have fullV : Set.range (𝓘(ℂ,Space n) : Space n → Space n) ∈ 𝓝 x :=
    Filter.mem_of_superset Filter.univ_mem (fun z _ => ⟨z, rfl⟩)
  have fullE : Set.range (𝓘(ℂ,E) : E → E) ∈ 𝓝 (f x) :=
    Filter.mem_of_superset Filter.univ_mem (fun z _ => ⟨z, rfl⟩)
  have cf : ContDiffAt ℂ ⊤ f x :=
    (contMDiffAt_iff.mp (hF x)).2.contDiffAt fullV
  have cg : ContDiffAt ℂ ⊤ g (f x) :=
    (contMDiffAt_iff.mp (hp (F x))).2.contDiffAt fullE
  let D := fderiv ℂ f x
  let B := fderiv ℂ g (f x)
  have df : HasFDerivAt f D x := (cf.differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivAt g B (f x) := (cg.differentiableAt (by simp)).hasFDerivAt
  have hfg : p ∘ F =ᶠ[𝓝 x] g ∘ f := by
    have hu : ∀ᶠ y in 𝓝 x, F y ∈ a.source :=
      (hF x).continuousAt (a.open_source.mem_nhds ax)
    filter_upwards [hu] with y hy
    change p (F y) = p (a.symm (a (F y)))
    rw [a.left_inv hy]
  have dcomp : HasFDerivAt (p ∘ F) (B.comp D) x :=
    (dg.comp x df).congr_of_eventuallyEq hfg
  have inj : Injective D.toLinearMap := by
    intro v w h
    apply hinj
    rw [dcomp.fderiv]
    exact congrArg B h
  have surj : Surjective D.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact inj
    · simp [Space, hdim]
  let e : Space n ≃L[ℂ] E :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨inj, surj⟩).toContinuousLinearEquiv
  have df' : HasFDerivAt f (e : Space n →L[ℂ] E) x := df
  let c := cf.toOpenPartialHomeomorph f df' (by simp)
  have cx : x ∈ c.source := cf.mem_toOpenPartialHomeomorph_source df' (by simp)
  have cy : a (F x) ∈ c.target := c.map_source cx
  have cc : ContDiffAt ℂ ⊤ c.symm (a (F x)) := cf.to_localInverse df' (by simp)
  let s : H → Space n := c.symm ∘ a
  have ca : ContinuousAt a (F x) := a.continuousAt ax
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Space n) ⊤ s (F x) := by
    have cs : ContinuousAt s (F x) := Tendsto.comp cc.continuousAt ca
    have co : ContDiffAt ℂ ⊤ (s ∘ a.symm) (a (F x)) := by
      apply cc.congr_of_eventuallyEq
      filter_upwards [a.open_target.mem_nhds (a.map_source ax)] with y hy
      change c.symm (a (a.symm y)) = c.symm y
      rw [a.right_inv hy]
    exact contMDiffAt_iff.mpr ⟨cs, co.contDiffWithinAt⟩
  refine ⟨s, hs, ?_, ?_⟩
  · filter_upwards [c.open_source.mem_nhds cx] with y hy
    exact c.left_inv hy
  · have sx : s (F x) = x := c.left_inv cx
    have hu : ∀ᶠ y in 𝓝 (s (F x)), F y ∈ a.source := by
      rw [sx]
      exact (hF x).continuousAt (a.open_source.mem_nhds ax)
    have h1 : ∀ᶠ z in 𝓝 (F x), F (s z) ∈ a.source := hs.continuousAt hu
    have h2 : ∀ᶠ z in 𝓝 (F x), a z ∈ c.target :=
      ca (c.open_target.mem_nhds cy)
    filter_upwards [a.open_source.mem_nhds ax, h1, h2] with z hz hsz hzc
    have he : a (F (s z)) = a z := c.right_inv hzc
    exact (a.left_inv hsz).symm.trans
      ((congrArg (fun w => a.symm w) he).trans (a.left_inv hz))

/- Compactness and the local left inverse identities make each fiber
finite. This also covers an empty fiber. -/
private lemma finiteFiberOfGerms {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) (g : Y) (hk : IsCompact (f ⁻¹' {g}))
    (hinv : ∀ x ∈ f ⁻¹' {g}, ∃ s : Y → X, ∀ᶠ y in 𝓝 x, s (f y) = y) :
    (f ⁻¹' {g}).Finite := by
  classical
  let K : Set X := f ⁻¹' {g}
  have neighborhoods (x : K) : ∃ O : Set X, IsOpen O ∧ x.val ∈ O ∧
      ∀ y ∈ O, f y = g → y = x.val := by
    obtain ⟨s, hl⟩ := hinv x.val x.property
    have hm : {y | s (f y) = y} ∈ 𝓝 x.val := hl
    obtain ⟨O, hsub, hO, hx⟩ := mem_nhds_iff.mp hm
    refine ⟨O, hO, hx, ?_⟩
    intro y hy hfy
    have h1 : s (f y) = y := hsub hy
    have h2 : s (f x.val) = x.val := hsub hx
    have hfx : f x.val = g := x.property
    rw [hfy] at h1
    rw [hfx] at h2
    exact h1.symm.trans h2
  choose O hO hm hu using neighborhoods
  have hcover : K ⊆ ⋃ x : K, O x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hm ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover O hO hcover
  refine (t.finite_toSet.image (fun x : K => x.val)).subset ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hxt, hxy⟩ := Set.mem_iUnion.mp hx
  exact ⟨x, hxt, (hu x y hxy hy).symm⟩

/-- For a connected complex Lie group of complex dimension n, a
holomorphic factorization of a polynomial map regular at zero admits
a nonempty proper local biholomorphic restriction with finite fibers.

Properness is expressed by compact inverse images of compact subsets of
U in the ambient spaces. Since U and its inverse image are open, the
ambient holomorphic inverse germs are also inverse germs of the restriction. -/
theorem existsProperPolynomialRestriction
    [Group H] [T2Space H] [ConnectedSpace H] [LieGroup 𝓘(ℂ,E) ⊤ H]
    (hdim : Module.finrank ℂ E = n)
    (F : Space n → H) (p : H → Space n)
    (hF : ContMDiff 𝓘(ℂ,Space n) 𝓘(ℂ,E) ⊤ F)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,Space n) ⊤ p)
    (hpoly : ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ x : Space n, ∀ i : Fin n, p (F x) i = MvPolynomial.eval x (Q i))
    (h0 : ∃ L : Space n ≃L[ℂ] Space n,
      HasFDerivAt (p ∘ F) (L : Space n →L[ℂ] Space n) 0) :
    ∃ b : H → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ b ∧
      let U : Set H := {g | b g ≠ 0}
      IsOpen U ∧ IsOpen (F ⁻¹' U) ∧ (F ⁻¹' U).Nonempty ∧
      (∀ K : Set H, IsCompact K → K ⊆ U → IsCompact (F ⁻¹' K)) ∧
      (∀ x ∈ F ⁻¹' U, HasHolomorphicInverseAt (Space n) E F x) ∧
      (∀ g ∈ U, (F ⁻¹' {g}).Finite) := by
  obtain ⟨Q, hQ⟩ := hpoly
  obtain ⟨L, hL⟩ := h0
  have he : p ∘ F = value Q := by
    funext x i
    exact hQ x i
  rw [he] at hL
  obtain ⟨Δ, hΔ, hne, hcompact, hinj⟩ := existsProperRegularLocus Q L hL
  rw [← he] at hne hcompact hinj
  let b : H → ℂ := fun g => MvPolynomial.eval (p g) Δ
  let U : Set H := {g | b g ≠ 0}
  have hd : ContMDiff 𝓘(ℂ,Space n) 𝓘(ℂ,ℂ) ⊤
      (fun y : Space n => MvPolynomial.eval y Δ) := by
    intro y
    exact contMDiffAt_iff.mpr
      ⟨hΔ.continuous.continuousAt, hΔ.contDiffAt.contDiffWithinAt⟩
  have hb : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ b := hd.comp hp
  have hopen : IsOpen U := by
    have hclosed : IsClosed {g : H | b g = 0} :=
      isClosed_eq hb.continuous continuous_const
    exact hclosed.isOpen_compl
  have hproper : ∀ K : Set H, IsCompact K → K ⊆ U → IsCompact (F ⁻¹' K) := by
    intro K hK hKU
    have hc : IsCompact ((p ∘ F) ⁻¹' (p '' K)) := by
      apply hcompact _ (hK.image hp.continuous)
      rintro _ ⟨g, hg, rfl⟩
      exact hKU hg
    refine hc.of_isClosed_subset (hK.isClosed.preimage hF.continuous) ?_
    intro x hx
    exact ⟨F x, hx, rfl⟩
  have hlocal : ∀ x ∈ F ⁻¹' U, HasHolomorphicInverseAt (Space n) E F x := by
    intro x hx
    exact inverseGermOfComposite hdim F p hF hp x (hinj x hx)
  obtain ⟨x, hx⟩ := hne
  refine ⟨b, hb, hopen, hopen.preimage hF.continuous, ⟨x, hx⟩,
    hproper, hlocal, ?_⟩
  intro g hg
  have hs : ({g} : Set H) ⊆ U := Set.singleton_subset_iff.mpr hg
  apply finiteFiberOfGerms F g (hproper {g} isCompact_singleton hs)
  intro y hy
  obtain ⟨s, _, hl, _⟩ := hlocal y (hs hy)
  exact ⟨s, hl⟩

end ComplexFiberBundle.Algebra.LieGroups

end
