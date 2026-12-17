import ComplexFiberBundle.Geometry.HodgeVariation.PlotSaturatedDescent

noncomputable section
open Set Filter Topology
open scoped Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n m : ℕ} {V : Set (Coord n)} {f : Coord n → Coord n}
    {Γ : Type} [Group Γ] [Finite Γ] {a : Γ → Coord n → Coord n}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

namespace OpenOrbit
variable (C : OpenOrbit V f a) {x : Coord n}

include C in
theorem vector_descent {G : Coord n → E} (hx : x ∈ V)
    (hG : ∀ z ∈ V, DifferentiableAt ℂ (G ∘ f) z) :
    DifferentiableAt ℂ G (f x) := by
  let e : E ≃L[ℂ] Coord (Module.finrank ℂ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Coord])
  have he : DifferentiableAt ℂ (e ∘ G) (f x) := by
    apply differentiableAt_pi.mpr
    intro i
    apply C.descent hx
    exact fun z hz => differentiableAt_pi.mp (e.differentiableAt.comp _ (hG z hz)) i
  exact (e.symm.differentiableAt.comp _ he).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (e.symm_apply_apply _).symm)

include C in
theorem local_descent {G : Coord n → E} (hx : x ∈ V)
    (hG : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (G ∘ f) z) :
    ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℂ G z := by
  obtain ⟨W,hw,ho,hx'⟩ := mem_nhds_iff.mp (hG.and (C.op.eventually_mem hx))
  have hi : W ⊆ V := fun _ h => (hw h).2
  let U := V ∩ f ⁻¹' (f '' W)
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [C.op.mem_nhds hy.1,(C.hol y hy.1).continuousAt
      ((C.open_map W hi ho).mem_nhds hy.2)] with z h h'
    exact ⟨h,h'⟩
  have hC : OpenOrbit U f a := by
    refine ⟨hu,fun L hL => C.open_map L (hL.trans inter_subset_left),fun z hz => C.hol z hz.1,
      ?_,fun g z hz => C.act g z hz.1,fun z hz => C.identity _ hz.1,
      fun g h z hz => C.composition _ _ _ hz.1,fun z hz w h => C.orbits z hz.1 w h.1⟩
    intro g z hz
    exact ⟨C.mem g z hz.1,show f (a g z) ∈ f '' W by rw [C.invariant g hz.1]; exact hz.2⟩
  have hd : ∀ y ∈ U, DifferentiableAt ℂ (G ∘ f) y := by
    rintro y ⟨hy,z,hz,hzy⟩
    obtain ⟨g,rfl⟩ := (C.orbits y hy z (hi hz)).mp hzy.symm
    apply ((hw hz).1.comp y (C.act g y hy)).congr_of_eventuallyEq
    exact (C.op.eventually_mem hy).mono fun w hw' => congrArg G (C.invariant g hw').symm
  filter_upwards [(C.open_map W hi ho).mem_nhds (mem_image_of_mem f hx')] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact hC.vector_descent ⟨hi hy,mem_image_of_mem f hy⟩ hd

include C in
/-- Extend a scalar or vector germ through a finite orbit map. At a branch
point the sum over the group counts each selected lift once for every
element of the stabilizer. No local section of the map is needed. -/
theorem extend_germ (hx : x ∈ V) {T : Set (Coord n)} {F : Coord n → Option E}
    {H : Coord n → E} (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ H z)
    (he : ∀ᶠ z in 𝓝 x, f z ∈ T → F (f z) = some (H z)) :
    ∃ G : Coord n → E, (∀ᶠ z in 𝓝 (f x), DifferentiableAt ℂ G z) ∧
      ∀ᶠ z in 𝓝 (f x), z ∈ T → F z = some (G z) := by
  let _ := Fintype.ofFinite Γ
  let R := range (fun g => a g x) \ {x}
  have hr : Rᶜ ∈ 𝓝 x :=
    (show R.Finite from (finite_range (fun g => a g x)).sdiff).isClosed.isOpen_compl.mem_nhds
      (fun h => h.2 rfl)
  obtain ⟨U,hu,hc,hs⟩ := exists_mem_nhds_isClosed_subset hr
  let J (y : Coord n) := if y ∈ U then H y else 0
  let K := Finset.univ.filter fun g => a g x = x
  have hk : K.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.identity x hx⟩⟩
  have hn : (K.card : ℂ) ≠ 0 := by exact_mod_cast hk.card_pos.ne'
  have point (g : Γ) : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ (J ∘ a g) y ∧
      (f y ∈ T → J (a g y) = if a g x = x then H y else 0) := by
    by_cases hg : a g x = x
    · have ha : Tendsto (a g) (𝓝 x) (𝓝 x) := by
        simpa only [hg] using (C.act g x hx).continuousAt.tendsto
      have e : J ∘ a g =ᶠ[𝓝 x] H ∘ a g := by
        filter_upwards [ha hu] with y hy
        exact ite_eq_left hy
      filter_upwards [e,e.eventuallyEq_nhds,ha.eventually hd,he,ha.eventually he,
        C.op.eventually_mem hx] with y ey e' dy hy hgy hy'
      refine ⟨(dy.comp y (C.act g y hy')).congr_of_eventuallyEq e',fun ht => ?_⟩
      rw [ite_eq_left hg]
      have ht' : f (a g y) ∈ T := by rw [C.invariant g hy']; exact ht
      exact ey.trans (Option.some.inj ((hgy ht').symm.trans
        ((congrArg F (C.invariant g hy')).trans (hy ht))))
    · have e : J ∘ a g =ᶠ[𝓝 x] fun _ => 0 := by
        have hm : a g x ∈ Uᶜ := fun h => hs h ⟨⟨g,rfl⟩,hg⟩
        filter_upwards [(C.act g x hx).continuousAt (hc.isOpen_compl.mem_nhds hm)] with y hy
        exact ite_eq_right hy
      filter_upwards [e,e.eventuallyEq_nhds] with y ey e'
      exact ⟨(differentiableAt_const _).congr_of_eventuallyEq e',
        fun _ => ey.trans (ite_eq_right hg).symm⟩
  let A (z : Coord n) := (K.card : ℂ)⁻¹ • ∑ g, (J ∘ a g) z
  have hf (y z : Coord n) (hy : y ∈ V) (hz : z ∈ V) (e : f y = f z) : A y = A z := by
    obtain ⟨g,rfl⟩ := (C.orbits y hy z hz).mp e
    unfold A
    simp only [Function.comp_apply,← C.composition _ _ y hy]
    exact congrArg ((K.card : ℂ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulRight g) (fun i => J (a i y))).symm
  let G (t : Coord n) := if h : ∃ z ∈ V, f z = t then A h.choose else 0
  have hG (y) (hy : y ∈ V) : G (f y) = A y := by
    have t : ∃ z ∈ V, f z = f y := ⟨y,hy,rfl⟩
    unfold G
    rw [dite_eq_left t]
    exact hf _ _ t.choose_spec.1 hy t.choose_spec.2
  have hA : G ∘ f =ᶠ[𝓝 x] A := (C.op.eventually_mem hx).mono hG
  have h₁ := Filter.eventually_all.mpr point
  refine ⟨G,C.local_descent hx ?_,?_⟩
  · filter_upwards [h₁,hA.eventuallyEq_nhds] with y hy he'
    apply DifferentiableAt.congr_of_eventuallyEq _ he'
    exact (DifferentiableAt.fun_sum fun g _ => (hy g).1).const_smul _
  · apply open_transfer C.op hx C.open_map
    filter_upwards [h₁,hA,he] with y hy h₀ he'
    intro ht
    have hsum : (∑ g, (J ∘ a g) y) = (K.card : ℂ) • H y := by
      simp only [Function.comp_apply,fun g => (hy g).2 ht,← Finset.sum_filter,
        Finset.sum_const,K, Nat.cast_smul_eq_nsmul]
    rw [he' ht,show G (f y) = A y from h₀]
    unfold A
    rw [hsum,inv_smul_smul₀ hn]

end OpenOrbit

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
end
