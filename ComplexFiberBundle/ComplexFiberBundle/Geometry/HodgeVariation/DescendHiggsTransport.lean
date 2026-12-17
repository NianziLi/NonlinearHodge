import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFiberGluing

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked Marked.Block JointReal Unramified
open SurfaceMarking SurfaceMarking.RadialMark SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing
open DiskParametrix DiskParametrix.ProductComparison DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l s v₁ v₂ v₃ v₄ y i

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] [CompactSpace S]
    {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {g : ℕ} {H : Charts G Z η} {e : η}

local instance : ChartedSpace SurfaceMarking.Plane S := smoothCharts S

variable {o : SurfaceOrientation S} (A : UnifiedDiskPatch.{s,s} o g)
    (a : ComplexAtlas S) (hG : ComplexSemisimple H e)

local notation "A₀" => (A.R.familyCharts A.m)
local notation "F₀" => (ℂ × Z)

local notation "N₀" => (manifoldBase A.R.base (3*g-3))


variable {U : Type*} [TopologicalSpace U] (M : ComplexBase U)

/-- In each Teichmueller chart the isomorphism of marked curves is read
in the original relative coordinates. Its inverse transports the tensors
back to the family. The assertion quantifies over all types together. -/
def TransportInChart (φ : U → A.R.base) : Prop :=
  ∀ {Y : U → Type y} [∀ t, TopologicalSpace (Y t)] {μ : Type i}
    (b : ∀ t, Y t ≃ₜ S) (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (b t) (A₀ (φ t))))
    (O : ∀ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG, FiniteSlices.{l} (ambient hG A₀ δ)),
    (∀ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG, OriginalFibration hG b d δ M) →
    (∀ δ, JointAtlas.{u,v,w,l,s,v₁,v₂,v₃,v₄} A a hG δ (O δ)) →
    CenteredPullback hG A₀ φ b d O N₀ h

theorem disk_transport (hg : HasGenus S g) (h2 : 2 ≤ g)
    {φ : U → A.R.base} (hφ : ComplexBase.Hol M N₀ φ) :
    TransportInChart.{u,v,w,l,s,v₁,v₂,v₃,v₄,y,i} A a hG M φ := by
  let _ := hg.1
  intro Y _ μ b d h O hs ho
  exact original_centered_bihol hG A₀ φ b d O hφ hs
    (fun δ => JointAtlas.charts A a hG δ (O δ) hg h2 (ho δ)) h

section
variable [TopologicalSpace ↥(smoothClasses.{s,s} o)]
    [ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{s,s} o)]
    [IsManifold 𝓘(ℂ,Coord (3*g-3)) 1 ↥(smoothClasses.{s,s} o)]

/-- Holomorphic transport in centered charts along an arbitrary map to
the space of marked curves, for every smooth bundle type at once. -/
theorem transport_local (hg : HasGenus S g) (h2 : 2 ≤ g)
    (T : TeichAtlas.{s,s} o g)
    (Φ : U → ↥(smoothClasses.{s,s} o))
    (hΦ : ComplexBase.Hol M (manifoldBase _ (3*g-3)) Φ)
    (s : U) :
    ∃ (D : UnifiedDiskPatch.{s,s} o g) (W : Opens U) (hs : s ∈ W),
      ComplexBase.Hol (restrictedBase M W) M Subtype.val ∧
      (∀ (P : DeRhamCharts.Parameter) (q : P.Pts → ↥W), M.plots P (fun t => (q t).val) →
        (restrictedBase M W).plots P q) ∧
      ∃! φ : ↥W → D.R.base, ComplexBase.Hol (restrictedBase M W)
        (manifoldBase _ (3*g-3)) φ ∧ φ ⟨s,hs⟩ = D.R.origin ∧
        (∀ t, diskClass D (φ t) = Φ t.val) ∧
        TransportInChart.{u,v,w,l,s,v₁,v₂,v₃,v₄,y,i} D a hG (restrictedBase M W) φ := by
  obtain ⟨D,W,hx,hi,hp,φ,⟨hφ,ho,he⟩,hu⟩ := T.disk_restriction Φ hΦ s
  exact ⟨D,W,hx,hi,hp,φ,⟨hφ,ho,he,disk_transport D a hG _ hg h2 hφ⟩,
    fun ψ h => hu ψ ⟨h.1,h.2.1,h.2.2.1⟩⟩

end

namespace Global

variable {μ : Type i} {Y : U → Type y} [∀ t, TopologicalSpace (Y t)]
    (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ) (b : ∀ t, Y t ≃ₜ S)
    (Φ : U → ↥(smoothClasses.{s,s} o))
    {Z₁ : Type*} (π : Z₁ → ↥(smoothClasses.{s,s} o)) (q : Plots Z₁)

/-- Fix the family and one isomorphism to the pulled-back universal
curve. Here b is its inverse on the marked surfaces and α changes the
target marking to its disk trivialization. The quotient chart ι belongs
to the target alone. -/
structure Window (x : U) where
  D : UnifiedDiskPatch.{s,s} o g
  W : Opens U
  mem : x ∈ W
  φ : ↥W → D.R.base
  hol : ComplexBase.Hol (restrictedBase M W) (manifoldBase _ (3*g-3)) φ
  eqn : ∀ t, diskClass D (φ t) = Φ t.val
  α : D.R.base → S ≃ₜ S
  change : Rechart.Change (X := fun t : ↥W => Y t.val) (restrictedBase M W)
    (fun t => d t.val)
    (fun t => markedCurveCharts ((b t.val).trans (α (φ t))) (D.R.familyCharts D.m (φ t)))
  O : ∀ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG,
    FiniteSlices.{l} (ambient hG (D.R.familyCharts D.m) δ)
  relative : ∀ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG,
    OriginalFibration (Y := fun t : ↥W => Y t.val) hG
      (fun t => (b t.val).trans (α (φ t))) (fun t => d t.val) δ (restrictedBase M W)
  joint : ∀ δ, JointAtlas.{u,v,w,l,s,v₁,v₂,v₃,v₄} D a hG δ (O δ)
  ι : (Σ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG, dst hG (D.R.familyCharts D.m) δ) → Z₁
  inj : Function.Injective ι
  covers : ∀ z, π (ι z) = diskClass D z.2.1
  full : ∀ z t, π z = diskClass D t → ∃ p, ι p = z ∧ p.2.1 = t
  chart : ∀ T f, jointPlots hG (D.R.familyCharts D.m) (fun δ => (O δ).maps) T f →
    q T (fun t => ι (f t))

variable {a hG M d b Φ π q} {x : U}
  (C : Window.{u,v,w,l,s,v₁,v₂,v₃,v₄,y,i} (g := g) (o := o) a hG M d b Φ π q x)

namespace Window

abbrev mark (t : ↥C.W) := (b t.val).trans (C.α (C.φ t))
abbrev coord (t : ↥C.W) := d t.val
abbrev curve := C.D.R.familyCharts C.D.m

abbrev Local := Σ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG, original hG C.mark C.coord δ

abbrev map := namedPullback.{u,v,w} (D := surfaceAtlas a)
  hG C.curve C.φ C.mark C.coord C.change

abbrev source := originalPlots.{u,v,w} (D := surfaceAtlas a) hG C.mark C.coord (restrictedBase M C.W)

def point (y : C.Local) : U := y.2.1.val

def image (y : C.Local) : Z₁ := C.ι ⟨(C.map y).1,(C.map y).2.val.1⟩

theorem disk (hg : HasGenus S g) (h2 : 2 ≤ g) :
    CenteredPullback hG C.curve C.φ C.mark C.coord C.O
      (manifoldBase _ (3*g-3)) C.change :=
  disk_transport C.D a hG _ hg h2 C.hol C.mark C.coord C.change C.O C.relative C.joint

theorem projects (hg : HasGenus S g) (h2 : 2 ≤ g) (y : C.Local) :
    π (C.image y) = Φ (C.point y) := by
  have h := (C.disk hg h2).2.2.2.1 y
  exact (C.covers _).trans ((congrArg (diskClass C.D) h.2.2.1).trans (C.eqn y.2.1))

theorem inject (hg : HasGenus S g) (h2 : 2 ≤ g)
    (y z : C.Local) (h : C.point y = C.point z) (e : C.image y = C.image z) : y = z := by
  have p : (C.map y).2.val.2 = (C.map z).2.val.2 :=
    ((C.disk hg h2).2.2.2.1 y).2.1.trans ((Subtype.ext h).trans
      ((C.disk hg h2).2.2.2.1 z).2.1.symm)
  have he := C.inj e
  apply C.map.injective
  generalize C.map y = Y₁ at p he ⊢
  generalize C.map z = Y₂ at p he ⊢
  rcases Y₁ with ⟨i,⟨⟨u,t⟩,hu⟩⟩
  rcases Y₂ with ⟨j,⟨⟨v,s⟩,hv⟩⟩
  change (Sigma.mk i u) = Sigma.mk j v at he
  cases he
  change t = s at p
  cases p
  rfl

theorem onto (hg : HasGenus S g) (h2 : 2 ≤ g) (t : ↥C.W) (z : Z₁) (hz : π z = Φ t.val) :
    ∃ y, C.point y = t.val ∧ C.image y = z := by
  obtain ⟨⟨δ,p⟩,hp,he⟩ := C.full z (C.φ t) (hz.trans (C.eqn t).symm)
  let w : Σ δ : Model.Index.{u,v,w} (surfaceAtlas a) hG, product hG C.curve C.φ δ :=
    ⟨δ,⟨(p,t),he⟩⟩
  let y := C.map.symm w
  have e : C.map y = w := C.map.apply_symm_apply _
  have hv : (C.map y).2.val.2 = y.2.1 := ((C.disk hg h2).2.2.2.1 y).2.1
  rw [e] at hv
  refine ⟨y,congrArg Subtype.val hv.symm,?_⟩
  unfold image
  rw [e]
  exact hp

theorem maps (hg : HasGenus S g) (h2 : 2 ≤ g) (T : DeRhamCharts.Parameter)
    (f : T.Pts → C.Local) (hf : C.source T f) : q T (fun t => C.image (f t)) := by
  have h := C.disk hg h2
  have he := h.2.2.2.2.2.2.2.1 T f hf
  have hh := h.2.2.2.1
  apply C.chart
  simp only [fun z => (hh z).2.2.2] at he
  exact he

end Window

/-- Transport of the fixed original family. The statements about all
individual branches include the two directions on each fiber. The
global map on the original fiber classes is independent of the window,
is holomorphic for the original quotient tests, and covers Φ. -/
theorem descendHiggsTransport (hg : HasGenus S g) (h2 : 2 ≤ g)
    (R : ∀ t, Window.{u,v,w,l,s,v₁,v₂,v₃,v₄,y,i} (g := g) (o := o) a hG M d b Φ π q t)
    (τ : Z₁ → Model.Index.{u,v,w} (surfaceAtlas a) hG)
    (hτ : ∀ t z, τ ((R t).ι z) = z.1) :
    (∀ t, CenteredPullback hG (R t).curve (R t).φ (R t).mark (R t).coord (R t).O
      (manifoldBase _ (3*g-3)) (R t).change) ∧
    (∀ i j (y : (R j).Local), (R j).point y ∈ (R i).W →
      ∃! z : (R i).Local, (R i).point z = (R j).point y ∧
        (R i).image z = (R j).image y) ∧
    Gluing.Branches (Q := fun t => (R t).Local) (fun t => (R t).point)
      (fun t => (R t).image) Φ π (fun t => (R t).source) q (fun _ z => z.1) τ ∧
    Gluing.Glued (Q := fun t => (R t).Local) (fun t => (R t).point)
      (fun t => (R t).image) Φ π (fun t => (R t).source) q := by
  have main : Gluing.Glued (Q := fun t => (R t).Local) (fun t => (R t).point)
      (fun t => (R t).image) Φ π (fun t => (R t).source) q :=
    Gluing.glue _ _ _ _ (fun t => (R t).projects hg h2)
      (fun t => (R t).inject hg h2) (fun t => (R t).onto hg h2 ⟨t,(R t).mem⟩)
      (fun t => (R t).maps hg h2)
  have ht (t : U) (z : (R t).Local) : τ ((R t).image z) = z.1 :=
    (hτ t _).trans (((R t).disk hg h2).2.2.2.1 z).1
  refine ⟨fun t => (R t).disk hg h2,?_,
    Gluing.branches _ _ _ _ _ _ ht (fun t => (R t).maps hg h2) main,main⟩
  intro i j y h
  obtain ⟨z,hz,he⟩ := (R i).onto hg h2 ⟨_,h⟩ _ ((R j).projects hg h2 y)
  exact ⟨z,⟨hz,he⟩,fun z' hz' => (R i).inject hg h2 z' z
    (hz'.1.trans hz.symm) (hz'.2.trans he.symm)⟩

end Global

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
