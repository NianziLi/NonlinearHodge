import ComplexFiberBundle.Geometry.HodgeVariation.RelativeMarking
import ComplexFiberBundle.Geometry.HodgeVariation.CompactProductComparison

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas DiskParametrix.ProductComparison

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {W V K L : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
  [ChartedSpace W B] [ChartedSpace V T] [ChartedSpace K Y] [ChartedSpace L Z]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} [CompactSpace S]

omit [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace W B] in
/-- Compactness transports a germ along the entire central fiber to all
points of the nearby pullback fibers. -/
theorem RegularMark.uniform_fiber (hn : RegularMark V L o n)
    {base : B → T} (ha : ContinuousAt base x) {P : B × Z → Prop}
    (h : ∀ w : Fiber q (base x), ∀ᶠ r in 𝓝 (x,w.val), P r) :
    ∀ᶠ b in 𝓝 x, ∀ w : Fiber q (base b), P (b,w.val) := by
  let Q := fun r : B × S => (r.1,(n (base r.1) r.2).val)
  have he : ∀ᶠ b in 𝓝 x, ∀ s : S, P (Q (b,s)) := by
    apply uniform (P := P ∘ Q)
    intro s
    have hQ : ContinuousAt Q (x,s) :=
      continuousAt_fst.prodMk (hn.smooth.continuous.continuousAt.comp
        (f := fun r : B × S => (base r.1,r.2))
        ((ha.comp continuousAt_fst).prodMk continuousAt_snd))
    exact hQ.eventually (h (n (base x) s))
  filter_upwards [he] with b hb w
  obtain ⟨s,rfl⟩ := (n (base b)).surjective w
  exact hb s

set_option maxHeartbeats 2400000

/-- A pair of inverse germs over a holomorphic map of bases induces
a relative isomorphism on one uniform neighborhood. The inverse only
needs holomorphic representatives along the pullback. -/
theorem iso_of_germs (hm : RegularMark W K o m) (hn : RegularMark V L o n)
    (f : Fiber p x ≃ₜ Fiber q y) (base : B → T) (H : Y → Z) (G : B × Z → Y)
    (h₀ : base x = y) (ha : ∀ᶠ b in 𝓝 x, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 base b)
    (hc : ∀ w, H w.val = (f w).val)
    (hh : ∀ w : Fiber p x, ∀ᶠ z in 𝓝 w.val,
      ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,L) 1 H z ∧ q (H z) = base (p z) ∧ G (p z,H z) = z)
    (hg : ∀ w : Fiber q y, ∀ᶠ r in 𝓝 (x,w.val),
      q r.2 = base r.1 → p (G r) = r.1 ∧ H (G r) = r.2)
    (hr : ∀ w : Fiber q y, ∃ I : B × Z → Y, ∀ᶠ r in 𝓝 (x,w.val),
      ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 I r ∧
        (q r.2 = base r.1 → I r = G r)) :
    Nonempty (RelativeIso W V K L m n f) := by
  subst y
  let forward := fun z => ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,L) 1 H z ∧
    q (H z) = base (p z) ∧ G (p z,H z) = z
  let rep := fun r : B × Z => ∃ I : B × Z → Y, ∀ᶠ t in 𝓝 r,
    ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 I t ∧
      (q t.2 = base t.1 → I t = G t)
  let back := fun r : B × Z => rep r ∧ (q r.2 = base r.1 →
    p (G r) = r.1 ∧ H (G r) = r.2)
  have hf : ∀ᶠ b in 𝓝 x, ∀ z : Fiber p b, forward z.val :=
    hm.uniform_fiber (base := id) (P := forward ∘ Prod.snd) continuousAt_id
      fun w => continuousAt_snd.eventually (hh w)
  have hb : ∀ᶠ b in 𝓝 x, ∀ z : Fiber q (base b), back (b,z.val) := by
    apply hn.uniform_fiber (P := back) ha.self_of_nhds.continuousAt
    intro w
    obtain ⟨I,hI⟩ := hr w
    filter_upwards [hg w,eventually_eventually_nhds.mpr hI] with r h h'
    exact ⟨⟨I,h'⟩,h⟩
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (ha.and (hf.and hb))
  let A : Opens B := ⟨U,ho⟩
  have h1 (b : A) (z : Fiber p b.val) :
      ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,L) 1 H z.val ∧ q (H z.val) = base b.val ∧
        G (b.val,H z.val) = z.val := by
    have h : forward z.val := (hU b.property).2.1 z
    unfold forward at h
    rwa [z.property] at h
  have h2 (b : A) (z : Fiber q (base b.val)) :
      rep (b.val,z.val) ∧ p (G (b.val,z.val)) = b.val ∧ H (G (b.val,z.val)) = z.val :=
    ⟨((hU b.property).2.2 z).1, ((hU b.property).2.2 z).2 z.property⟩
  let e (b : A) : Fiber p b.val ≃ₜ Fiber q (base b.val) := {
    toFun := fun z => ⟨H z.val,(h1 b z).2.1⟩
    invFun := fun z => ⟨G (b.val,z.val),(h2 b z).2.1⟩
    left_inv := fun z => Subtype.ext (h1 b z).2.2
    right_inv := fun z => Subtype.ext (h2 b z).2.2
    continuous_toFun := by
      refine Continuous.subtype_mk (f := fun z : Fiber p b.val => H z.val) ?_ _
      exact continuous_iff_continuousAt.mpr fun z =>
        (h1 b z).1.continuousAt.comp continuous_subtype_val.continuousAt
    continuous_invFun := by
      refine Continuous.subtype_mk (f := fun z : Fiber q (base b.val) => G (b.val,z.val)) ?_ _
      apply continuous_iff_continuousAt.mpr
      intro z
      obtain ⟨I,hI⟩ := (h2 b z).1
      let j := fun w : Fiber q (base b.val) => (b.val,w.val)
      have hj : ContinuousAt j z := continuousAt_const.prodMk continuous_subtype_val.continuousAt
      apply (hI.self_of_nhds.1.continuousAt.comp (f := j) hj).congr_of_eventuallyEq
      filter_upwards [hj.eventually hI] with w hw
      exact (hw.2 w.property).symm }
  refine ⟨{ U := A, mem := hx, base := base, center := rfl
            analytic := fun _ h => (hU h).1
            iso := e, atCenter := hc, map := H, hol := ?_
            agrees := fun _ _ => rfl, back := G
            back_hol := fun t ht z => (h2 ⟨t,ht⟩ z).1
            back_agrees := fun _ _ => rfl }⟩
  exact fun z hz => (h1 ⟨p z,hz⟩ ⟨z,rfl⟩).1

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
