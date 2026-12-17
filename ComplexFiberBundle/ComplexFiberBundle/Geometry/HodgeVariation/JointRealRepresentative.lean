import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalGauge
import ComplexFiberBundle.Geometry.HodgeVariation.JointRealTest

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- In intersecting charts, the two coordinate expressions of mutually
inverse maps compose to the identity on a full neighborhood. -/
private theorem gauge_inverse_near {A : Atlas P E S G ι} {g : P ≃ₜ P}
    {i j : ι} {x : E} (hx : x ∈ (A.c i).target)
    (hy : g ((A.c i).symm x) ∈ (A.c j).source) :
    ((A.c i) ∘ g.symm ∘ (A.c j).symm) ∘ ((A.c j) ∘ g ∘ (A.c i).symm) =ᶠ[𝓝 x] id := by
  have hc : ContinuousAt (fun z => g ((A.c i).symm z)) x :=
    g.continuous.continuousAt.comp ((A.c i).symm.continuousAt hx)
  filter_upwards [(A.c i).open_target.eventually_mem hx,
    hc.eventually ((A.c j).open_source.eventually_mem hy)] with z hz hz'
  simp only [Function.comp_apply,(A.c j).left_inv hz',g.symm_apply_apply,
    (A.c i).right_inv hz,id_eq]

/-- Transport of the complex structure and Higgs tensor in one direction
implies the inverse transport equations for a smooth inverse map. -/
theorem inverse_transport {A : Atlas P E S G ι} {u v : FixedTensor ι E Z} {g : P ≃ₜ P}
    (h : transportsTensor A u v g) (hs : SmoothBundleMap A A g.symm) :
    transportsTensor A v u g.symm := by
  intro i j x hx hy
  let f := (A.c j) ∘ g.symm ∘ (A.c i).symm
  let k := (A.c i) ∘ g ∘ (A.c j).symm
  have hf : ContDiffAt ℝ ∞ f x := by
    have hf' := hs _ i j ((A.c i).map_target hx) hy
    rwa [(A.c i).right_inv hx] at hf'
  have hy' : f x ∈ (A.c j).target := (A.c j).map_source hy
  have hx' : g ((A.c j).symm (f x)) ∈ (A.c i).source := by
    dsimp only [f,Function.comp_apply]
    rw [(A.c j).left_inv hy,g.apply_symm_apply]
    exact (A.c i).map_target hx
  have hk : ContDiffAt ℝ ∞ k (f x) ∧ ∀ w,
      fderiv ℝ k (f x) (u.J j (f x) w) = v.J i (k (f x)) (fderiv ℝ k (f x) w) ∧
      u.Φ j (f x) w = v.Φ i (k (f x)) (fderiv ℝ k (f x) w) :=
    h j i (f x) hy' hx'
  have e₁ : k ∘ f =ᶠ[𝓝 x] id :=
    gauge_inverse_near (A := A) (i := i) (j := j) (g := g.symm) hx hy
  have e₂ : f ∘ k =ᶠ[𝓝 (f x)] id :=
    gauge_inverse_near (A := A) (i := j) (j := i) (g := g) hy' hx'
  have he : k (f x) = x := e₁.self_of_nhds
  have df := hf.differentiableAt (by simp)
  have dk := hk.1.differentiableAt (by simp)
  have left (w : E) : fderiv ℝ k (f x) (fderiv ℝ f x w) = w := by
    have d := dk.hasFDerivAt.comp x df.hasFDerivAt
    exact DFunLike.congr_fun (d.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq e₁)) w
  have right (w : E) : fderiv ℝ f x (fderiv ℝ k (f x) w) = w := by
    have df' : DifferentiableAt ℝ f (k (f x)) := by rwa [he]
    have d := df'.hasFDerivAt.comp (f := k) (f x) dk.hasFDerivAt
    have eq := d.unique ((hasFDerivAt_id (𝕜 := ℝ) (f x)).congr_of_eventuallyEq e₂)
    rw [he] at eq
    exact DFunLike.congr_fun eq w
  refine ⟨hf,?_⟩
  intro w
  have hw := hk.2 (fderiv ℝ f x w)
  rw [left,he] at hw
  refine ⟨?_,hw.2.symm⟩
  change fderiv ℝ f x (v.J i x w) = u.J j (f x) (fderiv ℝ f x w)
  rw [← hw.1,right]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}
    {m : ℕ} {U : Set (Coord m)}
    {J : ι → Coord m × E → E →L[ℝ] E} {Φ : ι → Coord m × E → E →L[ℝ] Z}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]
    (hg : ComplexSemisimple H e) (surface : Oriented D) (h : Principal A D H)
    (hT : IsOpen T.region) {q : T.Pts → Joint F A c H e}
    (hc : Marking T D (fun t => c (q t).1))
    (hs : ChartsJoint T D (fun t => c (q t).1))
    (hol : CurveHol T (fun t => c (q t).1))
    (L : α → Curve (Coord T.dim) D)
    (hl : Realizes (T := T) L (fun t => c (q t).1))
    (hq : Marked.represents (D := T) (X := fun _ => S) F (fun _ => A)
      (fun t => c (q t).1) H e (fun t => (q t).2.val))

include hg surface h hT hc hs hol hl hq

/-- The same points of the joint quotient have real smooth
representatives in the central bundle on a neighborhood of any point.
The two gauge identifications are those induced by the product. -/
theorem classifying_lift (t₀ : T.Pts) :
    ∃ U : Set (Coord T.dim), t₀.val ∈ U ∧ U ⊆ T.region ∧
    ∃ K J Φ, Lift U (q ∘ ret t₀) J Φ ∧ HolomorphicPair A (ℂ × Z) U K J Φ := by
  obtain ⟨v,f,hv,hf,hw⟩ := identifiedClassifyingFamily (V := fun _ => P)
    (A := fun _ => A) hg surface (fun _ => h) hT hc hs hol L hl hq
  obtain ⟨X,ha,_,hi,_,hp,_⟩ := hw t₀
  let R := X.coordinates hg hf (fun t => (v t).property.1) hc hol
  refine ⟨X.Y.U,ha.2.1,?_,R.K,R.J,R.Φ,⟨ha.1,?_,?_⟩,hp⟩
  · rintro _ ⟨t,_,rfl⟩
    exact t.property
  · exact fun b hb i x hx => (hp.smooth b hb i x hx).2
  rintro _ ⟨t,ht,rfl⟩
  have hv' : (q ∘ ret t₀) t.val = q t := by rw [Function.comp_apply,ret_val]
  rw [hv']
  let g := X.Y.R.f t ht
  have he : transportsTensor A (fixedTensorAt R.J R.Φ t.val) (v t).val g := by
    intro i j x hx hj s
    have hx' := (X.Y.R.smooth t ht).1 _ i j ((A.c i).map_target hx) hj
    rw [(A.c i).right_inv hx] at hx'
    have hk := (hi t ht i j x hx hj).2
    exact ⟨hx',fun w => ⟨(hk w).1,(hk w).2.symm⟩⟩
  exact ⟨v t,hv t,g,X.Y.R.proj t ht,X.Y.R.equivariant t ht,he,
    inverse_transport he (X.Y.R.smooth t ht).2⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
