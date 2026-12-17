import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryFiberMaps

/-! Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, Proposition 4.10, converse, source line 1570.

The radial family is the straight segment in a holomorphic coordinate ball.
The initial transport along the fixed piecewise smooth path identifies all
charts with the same reference fiber. The inverse uses the reversed radial
path followed by inverse reference transport. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

/-- A holomorphic chart about `c` with convex coordinate image. This includes
Euclidean coordinate balls and preserves the given coordinates for radial paths.
Both directions of the coordinate changes are complex differentiable. -/
structure CoordinateBall (n : ℕ) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (Coord n) S] (c : S) where
  coord : OpenPartialHomeomorph S (Coord n)
  center : c ∈ coord.source
  convexTarget : Convex ℝ coord.target
  compatible : ∀ i x, x ∈ coord.source → x ∈ (chartAt (Coord n) i).source →
    (ContDiffAt ℝ ∞ (fun z => chartAt (Coord n) i (coord.symm z)) (coord x) ∧
      DifferentiableAt ℂ (fun z => chartAt (Coord n) i (coord.symm z)) (coord x)) ∧
    (ContDiffAt ℝ ∞ (fun z => coord ((chartAt (Coord n) i).symm z))
        (chartAt (Coord n) i x) ∧
      DifferentiableAt ℂ (fun z => coord ((chartAt (Coord n) i).symm z))
        (chartAt (Coord n) i x))

section RadialPaths
variable {n : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]
  {c : S} (U : CoordinateBall n c)

namespace CoordinateBall

def line (z : ℝ × Coord n) : Coord n :=
  (1-z.1) • U.coord c + z.1 • z.2

lemma lineSmooth : ContDiff ℝ ∞ U.line :=
  ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
    (contDiff_fst.smul contDiff_snd)

lemma inside (s : U.coord.source) {r : ℝ} (hr : r ∈ timeInterval) :
    U.line (r,U.coord s.val) ∈ U.coord.target := by
  exact U.convexTarget (U.coord.map_source U.center) (U.coord.map_source s.property)
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel (1 : ℝ) r)

def ray (s : U.coord.source) (r : ℝ) : S := U.coord.symm (U.line (r,U.coord s.val))

/-- Local smooth extensions of the coordinate expression of a radial
family, jointly in time and the endpoint coordinate. -/
lemma rayFamily {Q : Type} (s : Q → U.coord.source) (a : Q) :
    Family n (fun q => U.coord (s q).val) (fun q => U.ray (s q)) a := by
  intro p hp i hi
  let e := chartAt (Coord n) i
  let w := (p,U.coord (s a).val)
  let W : Set (ℝ × Coord n) :=
    {z | U.line z ∈ U.coord.target ∧ U.coord.symm (U.line z) ∈ e.source}
  have hm : U.line w ∈ U.coord.target := U.inside (s a) hp
  have dl : ContinuousAt U.line w := U.lineSmooth.continuous.continuousAt
  have inv : ContinuousAt (fun z => U.coord.symm (U.line z)) w :=
    (U.coord.symm.continuousAt hm).comp dl
  have hw : W ∈ 𝓝 (p,U.coord (s a).val) :=
    (dl.eventually (U.coord.open_target.eventually_mem hm)).and
      (inv.eventually (e.open_source.eventually_mem hi))
  rw [nhds_prod_eq] at hw
  obtain ⟨D,hD,R,hR,hsub⟩ := Filter.mem_prod_iff.mp hw
  obtain ⟨D',hd,hdo,hp'⟩ := mem_nhds_iff.mp hD
  obtain ⟨R',hr,hro,ha⟩ := mem_nhds_iff.mp hR
  refine ⟨D',R',fun z => e (U.coord.symm (U.line z)),hdo,hp',hro,ha,?_,?_⟩
  · intro z hz
    have h : z ∈ W := hsub ⟨hd hz.1,hr hz.2⟩
    have dc := (U.compatible i (U.coord.symm (U.line z))
      (U.coord.map_target h.1) h.2).1.1
    rw [U.coord.right_inv h.1] at dc
    have dpath := dc.comp z U.lineSmooth.contDiffAt
    exact dpath.contDiffWithinAt
  · intro q hq r ht
    rfl

/-- The segment starts at the center and ends at the specified base point. -/
def radial (s : U.coord.source) : Leg n c s.val where
  curve := U.ray s
  start := by
    change U.coord.symm ((1-(0 : ℝ)) • U.coord c + (0 : ℝ) • U.coord s.val) = c
    rw [sub_zero,one_smul,zero_smul,add_zero,U.coord.left_inv U.center]
  finish := by
    change U.coord.symm ((1-(1 : ℝ)) • U.coord c + (1 : ℝ) • U.coord s.val) = s.val
    rw [sub_self,zero_smul,one_smul,zero_add,U.coord.left_inv s.property]
  smooth := by
    constructor
    · intro r hr
      have h : Continuous (fun t : ℝ => (t,U.coord s.val)) :=
        continuous_id.prodMk continuous_const
      have hl : ContinuousAt (fun t : ℝ => U.line (t,U.coord s.val)) r :=
        (U.lineSmooth.continuous.comp h).continuousAt
      have hc : ContinuousAt (U.ray s) r :=
        (U.coord.symm.continuousAt (U.inside s hr)).tendsto.comp hl.tendsto
      exact hc.continuousWithinAt
    · intro i r hr hi
      obtain ⟨D,R,G,hD,hm,_,hb,hG,he⟩ :=
        U.rayFamily (fun _ : ℝ => s) 0 r hr i hi
      have k : ContDiff ℝ ∞ (fun t : ℝ => (t,U.coord s.val)) :=
        contDiff_id.prodMk contDiff_const
      exact ⟨D,fun t => G (t,U.coord s.val),hD,hm,
        hG.comp k.contDiffOn (fun _ ht => ⟨ht,hb⟩),he 0 hb⟩

end CoordinateBall

/-- For any choice of coordinate balls, connectedness makes every center
accessible by a finite concatenation of their radial segments. -/
theorem routesFromReference [ConnectedSpace S] (o : S)
    (balls : ∀ b : S, CoordinateBall n b) (b : S) : Nonempty (Route n o b) := by
  let R : Set S := {x | Nonempty (Route n o x)}
  have loc (x : S) : ∀ᶠ y in 𝓝 x, y ∈ R ↔ x ∈ R := by
    filter_upwards [(balls x).coord.open_source.mem_nhds (balls x).center] with y hy
    let p := (balls x).radial ⟨y,hy⟩
    constructor
    · rintro ⟨q⟩
      exact ⟨Route.append q (Route.atom p.reverse)⟩
    · rintro ⟨q⟩
      exact ⟨Route.append q (Route.atom p)⟩
  have ho : o ∈ R := ⟨Route.atom ((balls o).radial ⟨o,(balls o).center⟩)⟩
  have op : IsOpen R := isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun _ e => e.mpr hx
  have cp : IsOpen Rᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (loc x).mono fun _ e hy => hx (e.mp hy)
  have all : R = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp cp,op⟩ ⟨o,ho⟩
  show b ∈ R
  rw [all]
  exact mem_univ _
end RadialPaths

section Assembly
variable {X S : Type u} {f : X → S} {o : S} {U : Set S}

def unpack (T : ∀ s : U, FiberAt f o ≃ FiberAt f s.val)
    (x : {x : X // f x ∈ U}) : U × FiberAt f o :=
  (⟨f x.val,x.property⟩,(T ⟨f x.val,x.property⟩).symm ⟨x.val,rfl⟩)

lemma unpackPoint (T : ∀ s : U, FiberAt f o ≃ FiberAt f s.val)
    (s : U) (x : FiberAt f s.val) (h : f x.val ∈ U) :
    unpack T ⟨x.val,h⟩ = (s,(T s).symm x) := by
  rcases s with ⟨s,hs⟩
  rcases x with ⟨x,hx⟩
  change f x = s at hx
  subst s
  rfl

def assemble (T : ∀ s : U, FiberAt f o ≃ FiberAt f s.val) :
    (U × FiberAt f o) ≃ {x : X // f x ∈ U} where
  toFun z := ⟨(T z.1 z.2).val,by rw [(T z.1 z.2).property]; exact z.1.property⟩
  invFun := unpack T
  left_inv := by
    rintro ⟨s,x⟩
    have h : f (T s x).val ∈ U := by rw [(T s x).property]; exact s.property
    exact (unpackPoint T s (T s x) h).trans (Prod.ext rfl ((T s).symm_apply_apply x))
  right_inv := by
    intro x
    apply Subtype.ext
    have e := congrArg Subtype.val ((T ⟨f x.val,x.property⟩).apply_symm_apply ⟨x.val,rfl⟩)
    exact e
end Assembly

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f} {A : OneZeroConnection P}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y} {o c : S}

lemma projectionSmooth (U : CoordinateBall n c)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {x : Q → X} {a : Q} (hx : Plot P x a) (hm : f (x a) ∈ U.coord.source) :
    ContDiffAt ℝ ∞ (fun q => U.coord (f (x q))) a := by
  obtain ⟨i,hi⟩ := P.covers (x a)
  have near := hx.1.eventually ((P.chart i).open_source.eventually_mem hi)
  have base : ContDiffAt ℝ ∞ (fun q => chartAt (Coord n) i.1 (f (x q))) a := by
    apply (hx.2 i hi).fst.congr_of_eventuallyEq
    filter_upwards [near] with q hq
    have e := congrArg Prod.fst (P.chart_eq i (x q) hq)
    exact e.symm
  have hcoord := (U.compatible i.1 (f (x a)) hm (P.inBase i _ hi)).2.1
  apply (hcoord.comp a base).congr_of_eventuallyEq
  filter_upwards [near] with q hq
  exact (congrArg U.coord ((chartAt (Coord n) i.1).left_inv (P.inBase i _ hq))).symm

/-- Smoothness in both directions, tested on arbitrary real smooth plots.
The level sets use the ambient adapted charts and the base uses its ball
coordinate. These are the product and restricted bundle smooth structures. -/
def SmoothBundleEquiv (P : ComplexBundle n m Y f) (U : CoordinateBall n c)
    (F : (U.coord.source × FiberAt f o) ≃ {x : X // f x ∈ U.coord.source}) : Prop :=
  (∀ z, f (F z).val = z.1.val) ∧
  (∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q],
    ∀ (s : Q → U.coord.source) (x : Q → FiberAt f o) (a : Q),
      ContDiffAt ℝ ∞ (fun q => U.coord (s q).val) a →
      Plot P (fun q => (x q).val) a → Plot P (fun q => (F (s q,x q)).val) a) ∧
  (∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q],
    ∀ (x : Q → {x : X // f x ∈ U.coord.source}) (a : Q),
      Plot P (fun q => (x q).val) a →
      ContDiffAt ℝ ∞ (fun q => U.coord (F.symm (x q)).1.val) a ∧
      Plot P (fun q => (F.symm (x q)).2.val) a)

/-- The radial chart based at c with reference fiber X_o. Its inverse is
reverse radial transport followed by the inverse of transport along sigma.
The final clause gives the complex-linear derivative and pullback identity
for the Kähler form in every pair of fiber coordinates. -/
theorem smoothUnitaryRadialTransport [ConnectedSpace S]
    (h : AssociatedKahler M d A) (H : CompleteConnection A)
    (σ : Route n o c) (U : CoordinateBall n c) :
    ∃ F : (U.coord.source × FiberAt f o) ≃ {x : X // f x ∈ U.coord.source},
      SmoothBundleEquiv P U F ∧
      (∀ (s : U.coord.source) (p : FiberAt f o),
        (F (s,p)).val = (parallel H (U.radial s) (walk H σ p)).val) ∧
      (∀ x, F.symm x =
        (⟨f x.val,x.property⟩,(walk H σ).symm
          (parallel H (U.radial ⟨f x.val,x.property⟩).reverse ⟨x.val,rfl⟩))) ∧
      ∀ s : U.coord.source, IsUnitary M ((walk H σ).trans (parallel H (U.radial s))) := by
  let T := fun s : U.coord.source => (walk H σ).trans (parallel H (U.radial s))
  refine ⟨assemble T,?_,fun _ _ => rfl,fun _ => rfl,?_⟩
  · refine ⟨fun z => (T z.1 z.2).property,?_,?_⟩
    · intro Q _ _ s x a hs hx
      have h0 := (routeSmooth H σ).1 Q x a hx
      exact familyEndpoint H (fun _ => c) (fun q => (s q).val)
        (fun q => U.radial (s q)) (fun q => walk H σ (x q))
        (fun q => U.coord (s q).val) a hs (U.rayFamily s a) h0
    · intro Q _ _ x a hx
      let s : Q → U.coord.source := fun q => ⟨f (x q).val,(x q).property⟩
      have hs : ContDiffAt ℝ ∞ (fun q => U.coord (s q).val) a :=
        projectionSmooth (P := P) U (x := fun q : Q => (x q).val) (a := a)
          hx (x a).property
      let y : Q → FiberAt f c := fun q =>
        parallel H (U.radial (s q)).reverse ⟨(x q).val,rfl⟩
      have hy : Plot P (fun q => (y q).val) a :=
        familyEndpoint H (fun q => (s q).val) (fun _ => c)
          (fun q => (U.radial (s q)).reverse) (fun q => ⟨(x q).val,rfl⟩)
          (fun q => U.coord (s q).val) a hs (reverseFamily (U.rayFamily s a)) hx
      exact ⟨hs,(routeSmooth H σ).2 Q y a hy⟩
  · intro s
    exact routeUnitary h H (Route.append σ (Route.atom (U.radial s)))

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport
end
