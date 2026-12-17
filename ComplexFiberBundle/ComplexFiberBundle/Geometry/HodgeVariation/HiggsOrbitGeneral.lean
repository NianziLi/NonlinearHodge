import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFlowDescent
import ComplexFiberBundle.Geometry.HodgeVariation.AdaptedHiggsAtlas

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {E P S G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P] [T2Space P]
  [TopologicalSpace S] [CompactSpace S]
  {B F Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {A : Atlas P E S G ι} {U : Set B} {K : ι → B × E → B →L[ℝ] E}
  {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}

omit [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S] in
lemma induced (h : HolomorphicPair A F U K J Φ) {b : B} (hb : b ∈ U) (v : B) :
    Field A (orbitField K b v) := by
  constructor
  · intro i x hx
    have e := (h.smooth b hb i x hx).1
    have hc : ContDiffAt ℝ ∞ (fun y : E => (b,y)) x := by fun_prop
    have hh : ContDiffAt ℝ ∞ (orbitField K b v i) x :=
      (e.comp x hc).clm_apply contDiffAt_const
    exact hh.contDiffWithinAt
  · intro i j x hx hy
    have he := congrArg Prod.snd (h.transition b hb i j x hx hy (v,0))
    simpa [orbitField,total,tangentChange] using he
  · intro i g x hx
    have he := congrArg Prod.snd (h.rightHolomorphic b hb i g x hx (v,0))
    simpa [orbitField,total] using he

def inChart (A : Atlas P E S G ι) (ψ : ℝ → P → P) (i : ι) (q : ℝ × E) :=
  A.c i (ψ q.1 ((A.c i).symm q.2))

variable [Group G] [TopologicalSpace G]
  {M L κ η : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {D : Charts S M κ} {H : Charts G L η}

/-- A smooth principal bundle in actual product charts over a compact smooth
base. Holomorphic tensors are expressed on U × P using compatible changes of
real coordinates and a local adapted complex atlas, common to all directions.
The coordinate formula below holds on an open cover of P and for every
real vertical tangent input u. It computes the derivative of the pullback
by the *actual* flow, at fixed parameter b, with the opposite sign to
the Cauchy–Riemann defect of the pair. -/
theorem higgsFamilyOrbitDerivative (pr : Principal A D H) (h : HolomorphicPair A F U K J Φ)
    {b : B} (hb : b ∈ U) (v : B) :
    ∃ r ψ φ, BundleFlow A (orbitField K b v) r ψ φ ∧ SmoothIsotopy D r φ ∧
      Glues A J Φ b v ∧ (∀ i x, x ∈ (A.c i).target → ∀ w,
        total K J i (b,x) (total K J i (b,x) w) = -w) ∧
      ∀ p : P, ∃ i, p ∈ (A.c i).source ∧
        total K J i (b,A.c i p) (v,0) = (Complex.I • v,orbitField K b v i (A.c i p)) ∧
        ∀ u, HasDerivAt (pullPair (J i) (Φ i) b (A.c i p) (inChart A ψ i) u)
          (-defect (J i) (Φ i) b (A.c i p) v u) 0 := by
  have H := induced h hb v
  obtain ⟨r,ψ,φ,hf⟩ := bundleFlow H
  refine ⟨r,ψ,φ,hf,smoothDescent pr hf,glued h hb v,?_,?_⟩
  · intro i x hx w
    obtain ⟨C,_⟩ := h.coordinates b hb i x hx
    exact C.square w
  intro p
  obtain ⟨i,D,f,hp,hx,patch,coords⟩ := hf.smooth p
  refine ⟨i,hp,by simp [total,orbitField],?_⟩
  intro u
  let x := A.c i p
  have hi := (A.c i).map_source hp
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hf.pos,hf.pos⟩
  have hn : Ioo (-r) r ×ˢ D ∈ 𝓝 ((0 : ℝ),x) :=
    (isOpen_Ioo.prod patch.op).mem_nhds ⟨h0,hx⟩
  have eq : ∀ t ∈ Ioo (-r) r, ∀ y ∈ D, inChart A ψ i (t,y) = f (t,y) := by
    intro t ht y hy
    simp only [inChart,(coords t ht y hy).1,(A.c i).right_inv (patch.val
      (show (t,y) ∈ _ from ⟨ht,hy⟩))]
  have hs : ContDiffAt ℝ ∞ (inChart A ψ i) (0,x) :=
    (patch.sm.contDiffAt hn).congr_of_eventuallyEq
      (mem_of_superset hn (fun q hq => eq q.1 hq.1 q.2 hq.2))
  obtain ⟨C,_⟩ := h.coordinates b hb i x hi
  have ha := C.toAdapted v
  have sm := h.smooth b hb i x hi
  have dw := ((H.smooth i).contDiffAt ((A.c i).open_target.mem_nhds hi)).differentiableAt (by simp)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply pairVariation ha dw (sm.2.1.differentiableAt (by simp))
    (sm.2.2.differentiableAt (by simp)) _ hs _ _ u
  · filter_upwards [patch.op.mem_nhds hx] with y hy
    exact (eq 0 h0 y hy).trans (patch.init y hy)
  · filter_upwards [patch.op.mem_nhds hx] with y hy
    have d := patch.ode y hy 0 h0
    rw [patch.init y hy] at d
    exact d.congr_of_eventuallyEq (mem_of_superset (isOpen_Ioo.mem_nhds h0)
      (fun t ht => eq t ht y hy))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
