import NonlinearBKNMorphism.Algebra.LieTheory.CartanSpanningReduction
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Topology.Homeomorph.TransferInstance

noncomputable section
open Filter Set Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

universe u

section Rename
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem smallHomeModel (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] : ∃ T : Type, Nonempty (X ≃ T) := by
  let tag (x : X) := {i : ℕ | ∃ b : countableBasis X, Encodable.encode b = i ∧ x ∈ b.val}
  have hinj : Function.Injective tag := by
    intro x y h
    by_contra hxy
    obtain ⟨b,hb,hx,hy⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ ({y} : Set X)ᶜ from hxy) isOpen_compl_singleton
    let k : countableBasis X := ⟨b,hb⟩
    have he : Encodable.encode k ∈ tag y := h ▸ (show Encodable.encode k ∈ tag x from ⟨k,rfl,hx⟩)
    obtain ⟨k',hk',hy'⟩ := he
    have eq := Encodable.encode_injective hk'
    rw [eq] at hy'
    exact hy hy' rfl
  exact ⟨Set.range tag,⟨Equiv.ofInjective tag hinj⟩⟩

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]

private abbrev renameCharts (e : X ≃ₜ Y) : ChartedSpace E Y where
  atlas := (fun c : OpenPartialHomeomorph X E => c.lift_openEmbedding e.isOpenEmbedding) ''
    atlas E X
  chartAt y := (chartAt E (e.symm y)).lift_openEmbedding e.isOpenEmbedding
  mem_chart_source y := ⟨e.symm y,mem_chart_source E _,e.apply_symm_apply y⟩
  chart_mem_atlas y := ⟨_,chart_mem_atlas E (e.symm y),rfl⟩

private theorem renameManifold (e : X ≃ₜ Y) [h : IsManifold 𝓘(ℂ,E) ∞ X] :
    letI := renameCharts E e
    IsManifold 𝓘(ℂ,E) ∞ Y := by
  let _ := renameCharts E e
  refine { compatible := ?_ }
  rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
  exact h.compatible hf hg

private def SameCharts [ChartedSpace E Y] (e : X ≃ₜ Y) : Prop :=
  (∀ x z, chartAt E (e x) (e z) = chartAt E x z) ∧
  ∀ x w, (chartAt E (e x)).symm w = e ((chartAt E x).symm w)

omit [NormedSpace ℂ E] in
private theorem renameSame (e : X ≃ₜ Y) :
    letI := renameCharts E e
    SameCharts E e := by
  let _ := renameCharts E e
  have eq (x : X) : chartAt E (e x) = (chartAt E x).lift_openEmbedding e.isOpenEmbedding := by
    change (chartAt E (e.symm (e x))).lift_openEmbedding e.isOpenEmbedding = _
    rw [e.symm_apply_apply]
  constructor
  · intro x z
    rw [eq,OpenPartialHomeomorph.lift_openEmbedding_apply]
  · intro x w
    rw [eq]; rfl

omit [NormedSpace ℂ E] in
private theorem sameRefl : SameCharts E (Homeomorph.refl X) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

variable {E} [ChartedSpace E Y] {e : X ≃ₜ Y}

omit [NormedSpace ℂ E] in
private theorem SameCharts.rev (h : SameCharts E e) : SameCharts E e.symm := by
  constructor
  · intro x z
    rw [← h.1 (e.symm x) (e.symm z), e.apply_symm_apply, e.apply_symm_apply]
  · intro x w
    apply e.injective
    rw [← h.2, e.apply_symm_apply,e.apply_symm_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace F A]
    [ChartedSpace F B] {j : A ≃ₜ B}

private theorem SameCharts.inCharts (h : SameCharts E e) (k : SameCharts F j)
    {f : X → A} {g : Y → B} (eq : ∀ x, g (e x) = j (f x)) (x : X) :
    writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) (e x) g =
    writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f := by
  funext z
  change chartAt F (g (e x)) (g ((chartAt E (e x)).symm z)) =
    chartAt F (f x) (f ((chartAt E x).symm z))
  rw [eq,h.2,eq,k.1]

private theorem SameCharts.diff (h : SameCharts E e) (k : SameCharts F j)
    {f : X → A} {g : Y → B} (eq : ∀ x, g (e x) = j (f x)) (x : X) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g (e x) ↔
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x := by
  have hx : extChartAt 𝓘(ℂ,E) (e x) (e x) = extChartAt 𝓘(ℂ,E) x x := h.1 x x
  rw [mdifferentiableAt_iff,mdifferentiableAt_iff,h.inCharts k eq,hx]
  refine and_congr_left' ⟨fun hc => ?_, fun hc => ?_⟩
  · have hfg : f = j.symm ∘ g ∘ e := by
      funext t; simp [eq]
    rw [hfg]
    exact j.symm.continuous.continuousAt.comp (hc.comp e.continuous.continuousAt)
  · have hgf : g = j ∘ f ∘ e.symm := by
      funext t
      simp only [Function.comp_apply,← eq,e.apply_symm_apply]
    rw [hgf]
    apply j.continuous.continuousAt.comp
    have hc' : ContinuousAt f (e.symm (e x)) := by rwa [e.symm_apply_apply]
    exact hc'.comp e.symm.continuous.continuousAt

private theorem SameCharts.deriv (h : SameCharts E e) (k : SameCharts F j)
    {f : X → A} {g : Y → B} (eq : ∀ x, g (e x) = j (f x)) (x : X) :
    chartD E F g (e x) = chartD E F f x := by
  have hx : extChartAt 𝓘(ℂ,E) (e x) (e x) = extChartAt 𝓘(ℂ,E) x x := h.1 x x
  unfold chartD
  by_cases hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x
  · rw [((h.diff k eq x).mpr hf).mfderiv,hf.mfderiv,h.inCharts k eq,hx]
    rfl
  · have hg := (h.diff k eq x).not.mpr hf
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl

private theorem SameCharts.hol (h : SameCharts E e) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) e := fun x =>
  ((sameRefl E).diff h (f := id) (g := e) (fun _ => rfl) x).2 mdifferentiableAt_id

end Rename

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y] {e : X ≃ₜ Y}

private theorem renameMul (h : SameCharts E e) (mul : ∀ a b, e (a * b) = e a * e b)
    (hm : HolMul E X) : HolMul E Y := by
  have eq : (fun p : Y × Y => p.1 * p.2) =
      e ∘ (fun p : X × X => p.1 * p.2) ∘ (fun p : Y × Y => (e.symm p.1, e.symm p.2)) := by
    funext p; simp [mul]
  unfold HolMul at *
  rw [eq]
  exact h.hol.comp (hm.comp ((h.rev.hol.comp mdifferentiable_fst).prodMk
    (h.rev.hol.comp mdifferentiable_snd)))

private theorem renameInv (h : SameCharts E e) (inv : ∀ a, e (a⁻¹) = (e a)⁻¹)
    (hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : X => x⁻¹)) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun y : Y => y⁻¹) := by
  have eq : (fun y : Y => y⁻¹) = e ∘ (fun x : X => x⁻¹) ∘ e.symm := by
    funext y; simp [inv]
  rw [eq]
  exact h.hol.comp (hi.comp h.rev.hol)

private theorem renameBracket (h : SameCharts E e) (mul : ∀ a b, e (a * b) = e a * e b)
    (inv : ∀ a, e (a⁻¹) = (e a)⁻¹) (one : e 1 = 1) :
    groupBracket E Y = groupBracket E X := by
  have eq (g : X) : chartD E E (conjBy (e g)) 1 = chartD E E (conjBy g) 1 := by
    have h0 := h.deriv h (f := conjBy g) (g := conjBy (e g))
      (fun x => by simp only [conjBy,mul,inv]) 1
    rwa [one] at h0
  funext a b
  have h1 := h.deriv (sameRefl E) (f := fun g : X => chartD E E (conjBy g) 1 b)
    (g := fun g : Y => chartD E E (conjBy g) 1 b) (fun x => by rw [eq];rfl) 1
  rw [one] at h1
  exact congrArg (fun f : E →L[ℂ] E => f a) h1

private theorem renameSemisimple (eq : groupBracket E Y = groupBracket E X)
    (ss : Semisimple E X) : Semisimple E Y := by
  have step : derivedStep E Y = derivedStep E X := by unfold derivedStep; rw [eq]
  unfold Semisimple NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn.derivedSeries
  rw [eq,step]
  exact ss

private theorem renameMaximal (u : X ≃* Y) (hu : Continuous u) (hu' : Continuous u.symm)
    (L : Subgroup X) (hL : IsMaximalCompact L) :
    IsMaximalCompact (L.map u.toMonoidHom) := by
  refine ⟨hL.1.image hu,?_⟩
  intro K hK hle
  have him : K.map u.symm.toMonoidHom = K.comap u.toMonoidHom :=
    Subgroup.map_equiv_eq_comap_symm u.symm K
  have hk : IsCompact (K.comap u.toMonoidHom : Set X) := by
    rw [← him]
    exact hK.image hu'
  have h0 := hL.2 _ hk (Subgroup.map_le_iff_le_comap.mp hle)
  have h1 := Subgroup.map_mono (f := u.toMonoidHom) h0
  rwa [Subgroup.map_comap_eq_self_of_surjective (show Function.Surjective u.toMonoidHom
    from u.surjective)] at h1

private theorem renameSpans (h : SameCharts E e) (u : X ≃* Y)
    (hs : ∀ y, u.symm y = e.symm y) (L : Subgroup X)
    (span : CompactSpans E (L.map u.toMonoidHom)) : CompactSpans E L := by
  have back (v : E) (hv : v ∈ subgroupLie E Y (L.map u.toMonoidHom)) :
      v ∈ subgroupLie E X L := by
    obtain ⟨c,⟨hc,hd⟩,hr⟩ := hv
    let c' := (MonoidHom.toAdditive u.symm.toMonoidHom).comp c
    have he (z : ℂ) : evalLine c' z = e.symm (evalLine c z) := hs _
    refine ⟨c',⟨?_,?_⟩,?_⟩
    · rw [funext he]; exact h.rev.hol.comp hc
    · have eq := (sameRefl ℂ).deriv h.rev (f := evalLine c) (g := evalLine c') he 0
      exact (congrArg (fun F : ℂ →L[ℂ] E => F 1) eq).trans hd
    · intro z
      obtain ⟨x,hx,hx'⟩ := hr z
      change u.symm (evalLine c z) ∈ L
      change u x = evalLine c z at hx'
      rwa [← hx',u.symm_apply_apply]
  intro v
  obtain ⟨a,ha,b,hb,he⟩ := span v
  exact ⟨a,back a ha,b,back b hb,he⟩

end Algebra

/-- Transport the entire criterion, including the iterated derivative defining
the bracket, across the embedding by the countable topological basis. -/
theorem reduceUniverse
    (small : ∀ (n : ℕ) (S : Type) [Group S] [TopologicalSpace S]
      [ChartedSpace (Vec n) S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
      [IsManifold 𝓘(ℂ,Vec n) ∞ S] (_ : HolMul (Vec n) S)
      (_ : MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹))
      (_ : Semisimple (Vec n) S) (L : Subgroup S) (_ : IsMaximalCompact L),
        CompactSpans (Vec n) L)
    (n : ℕ) (S : Type u) [Group S] [TopologicalSpace S] [ChartedSpace (Vec n) S]
    [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [IsManifold 𝓘(ℂ,Vec n) ∞ S]
    (hm : HolMul (Vec n) S)
    (hi : MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹))
    (hss : Semisimple (Vec n) S) (L : Subgroup S) (hL : IsMaximalCompact L) :
    CompactSpans (Vec n) L := by
  obtain ⟨T,⟨b⟩⟩ := smallHomeModel S
  let _ : Group T := b.symm.group
  let _ : TopologicalSpace T := b.symm.topologicalSpace
  let e : S ≃ₜ T := b.symm.homeomorph.symm
  let u : S ≃* T := b.symm.mulEquiv.symm
  let _ : ChartedSpace (Vec n) T := renameCharts (Vec n) e
  let _ : T2Space T := e.t2Space
  let _ : SecondCountableTopology T := e.symm.secondCountableTopology
  let _ : ConnectedSpace T := e.connectedSpace_iff.mp inferInstance
  let _ : IsManifold 𝓘(ℂ,Vec n) ∞ T := renameManifold (Vec n) e
  have h : SameCharts (Vec n) e := renameSame (Vec n) e
  have mul : ∀ x y, e (x*y) = e x * e y := fun x y => map_mul u x y
  have inv : ∀ x, e (x⁻¹) = (e x)⁻¹ := fun x => map_inv u x
  have one : e 1 = 1 := map_one u
  exact renameSpans h u (fun _ => rfl) L (small n T (renameMul h mul hm)
    (renameInv h inv hi) (renameSemisimple (renameBracket h mul inv one) hss)
    (L.map u.toMonoidHom) (renameMaximal u e.continuous e.symm.continuous L hL))

end ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
end
