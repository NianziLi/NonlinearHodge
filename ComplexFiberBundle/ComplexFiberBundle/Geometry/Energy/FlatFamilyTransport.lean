import ComplexFiberBundle.Geometry.Energy.ReductionAtlas
import ComplexFiberBundle.Geometry.Energy.SmoothConjugationLift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.28.
We use the transport description of flat principal connections. A smooth
family is a family of homotopy-invariant transport functors with smooth
path matrices in the parameter and smooth local parallel frames. The
local matrices are the actual short transports, as expressed by `short`.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy.GaugeVariation

set_option maxHeartbeats 2700000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
  {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
  {K : Subgroup G} {I : Set ℝ} {J : Type*}

/-- The matrices of a flat principal connection act by left multiplication
in the pointwise reference frames of P. The path laws give the fundamental
groupoid functor. The last four fields describe a parallel trivialization
on a neighborhood of each point for the smooth family. -/
structure FlatFamily (P : ReductionAtlas E X K I J) where
  transport : ℝ → {x y : X} → Path x y → G
  identity : ∀ t ∈ I, ∀ x : X, transport t (Path.refl x) = 1
  compose : ∀ t ∈ I, ∀ {x y z : X} (p : Path x y) (q : Path y z),
    transport t (p.trans q) = transport t q * transport t p
  reverse : ∀ t ∈ I, ∀ {x y : X} (p : Path x y), transport t p.symm = (transport t p)⁻¹
  flat : ∀ t ∈ I, ∀ {x y : X} (p q : Path x y),
    Path.Homotopic p q → transport t p = transport t q
  smoothAlong : ∀ (i j : J) {x y : X} (p : Path x y) (t : ℝ),
    x ∈ P.base i → t ∈ P.times i → y ∈ P.base j → t ∈ P.times j →
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞
      (fun s => (P.frame j y s)⁻¹ * transport s p * P.frame i x s) t
  patch : X → Set X
  patch_mem : ∀ x, patch x ∈ 𝓝 x
  paths : ∀ x y, y ∈ patch x → ∃ p : Path x y, ∀ r, p r ∈ patch x
  localT : X → X → ℝ → G
  short : ∀ x y, y ∈ patch x → ∀ p : Path x y, (∀ r, p r ∈ patch x) →
    ∀ t ∈ I, transport t p = localT x y t
  localSmooth : ∀ (i : J) (x y : X) (t : ℝ), x ∈ P.base i → y ∈ P.base i →
    y ∈ patch x → t ∈ P.times i →
    GReg E (fun z s => (P.frame i z s)⁻¹ * localT x z s * P.frame i x s) y t

variable {P : ReductionAtlas E X K I J}

/-- Conjugacy of the based monodromy representations. Homotopy invariance
makes testing the equation on all loops equivalent to testing on classes. -/
def Isomonodromic (D : FlatFamily P) : Prop :=
  ∃ o : X, ∀ t ∈ I, ∃ a : G, ∀ p : Path o o,
    D.transport t p = conjBy a (D.transport 0 p)

theorem localT_identity (D : FlatFamily P) (x : X) {t : ℝ} (ht : t ∈ I) :
    D.localT x x t = 1 := by
  have hx := mem_of_mem_nhds (D.patch_mem x)
  have hpath : ∀ r, Path.refl x r ∈ D.patch x := fun _ => hx
  exact (D.short x x hx (Path.refl x) hpath t ht).symm.trans (D.identity t ht x)

private theorem pathsFrom [ConnectedSpace X] (D : FlatFamily P) (o : X) :
    ∀ x : X, Nonempty (Path o x) := by
  let f (x : X) := Nonempty (Path o x)
  have hloc : ∀ x ∈ (univ : Set X), ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x _
    filter_upwards [D.patch_mem x] with y hy
    obtain ⟨p,_⟩ := D.paths x y hy
    apply propext
    constructor
    · rintro ⟨q⟩
      exact ⟨q.trans p.symm⟩
    · rintro ⟨q⟩
      exact ⟨q.trans p⟩
  intro x
  have he := constantOnConnected isPreconnected_univ f hloc (mem_univ o) (mem_univ x)
  change f x
  rw [he]
  exact ⟨Path.refl o⟩

/-- Pullback on transport matrices. -/
def pullTransport (A : X → ℝ → G) (t : ℝ) (x y : X) (m : G) : G :=
  (A y t)⁻¹ * m * A x t

def GaugeIdentity (D : FlatFamily P) (W : Set ℝ) (F u : X → ℝ → G) : Prop :=
  ∀ t ∈ W, ∀ {x y : X} (p : Path x y),
    pullTransport u t x y (pullTransport F t x y (D.transport t p)) = D.transport 0 p

variable [IsTopologicalGroup G] [LieGroup 𝓘(ℝ,E) ∞ G]

/-- Parallel extension of a conjugating map in a single base fiber.
The loop equation proves independence of the chosen paths. -/
private theorem parallelExtension [ConnectedSpace X] (D : FlatFamily P)
    (h₀ : 0 ∈ I) (o : X) (C : ℝ → G) (hC₀ : C 0 = 1)
    (W : Set ℝ) (hWI : W ⊆ I)
    (hC : ∀ t ∈ W, ∀ p : Path o o, D.transport t p * C t = C t * D.transport 0 p) :
    ∃ p : (∀ x : X, Path o x),
      let B (x : X) (t : ℝ) :=
        D.transport t (p x) * C t * (D.transport 0 (p x))⁻¹
      (∀ x, B x 0 = 1) ∧ ∀ {x y : X} (q : Path x y) (t : ℝ), t ∈ W →
        D.transport t q * B x t = B y t * D.transport 0 q := by
  classical
  let p (x : X) := Classical.choice (pathsFrom D o x)
  let B (x : X) (t : ℝ) := D.transport t (p x) * C t * (D.transport 0 (p x))⁻¹
  refine ⟨p,?_,?_⟩
  · intro x
    change B x 0 = 1
    simp only [B,hC₀,mul_one,mul_inv_cancel]
  · intro x y q t ht
    have htt := hWI ht
    have he := hC t ht (((p x).trans q).trans (p y).symm)
    rw [D.compose t htt,D.compose t htt,D.reverse t htt,
      D.compose 0 h₀,D.compose 0 h₀,D.reverse 0 h₀] at he
    change D.transport t q * B x t = B y t * D.transport 0 q
    calc
      _ = D.transport t (p y) * (((D.transport t (p y))⁻¹ *
          (D.transport t q * D.transport t (p x))) * C t) * (D.transport 0 (p x))⁻¹ := by
        unfold B
        group
      _ = B y t * D.transport 0 q := by
        rw [he]
        unfold B
        group

/-- A smooth family of flat bundle identifications, constructed from
smooth simultaneous conjugators of the holonomies. -/
theorem flatIdentifications [ConnectedSpace X] [FiniteDimensional ℝ E]
    [SecondCountableTopology G] (D : FlatFamily P) (h₀ : 0 ∈ I)
    (hm : Isomonodromic D) :
    ∃ W ∈ 𝓝 (0 : ℝ), W ⊆ I ∧ ∃ B : X → ℝ → G,
      (∀ x, B x 0 = 1) ∧ SmoothBetween P W zeroTime currentTime B ∧
      ∀ {x y : X} (p : Path x y) (t : ℝ), t ∈ W →
        D.transport t p * B x t = B y t * D.transport 0 p := by
  classical
  obtain ⟨o,hm⟩ := hm
  obtain ⟨k,hko,hkt⟩ := P.cover o 0 h₀
  let H (t : ℝ) (p : Path o o) := (P.frame k o t)⁻¹ * D.transport t p * P.frame k o t
  have htime : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ P.times k := (P.openTimes k).mem_nhds hkt
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : Path o o,
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s => H s p) t := by
    filter_upwards [htime] with t ht
    intro p
    exact D.smoothAlong k k p t hko ht hko ht
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ g : G, ∀ p : Path o o, H t p = conjBy g (H 0 p) := by
    filter_upwards [htime] with t ht
    obtain ⟨a,ha⟩ := hm t (P.times_sub k ht)
    refine ⟨(P.frame k o t)⁻¹ * a * P.frame k o 0,?_⟩
    intro p
    unfold H
    rw [ha p]
    unfold conjBy
    group
  obtain ⟨b,hb₀,hb⟩ := smoothConjugators H hs hf
  obtain ⟨W,hsub,hopen,hw₀⟩ := mem_nhds_iff.mp (htime.and hb)
  have hWI : W ⊆ I := fun _ ht => P.times_sub k (hsub ht).1
  let C (t : ℝ) := P.frame k o t * (b t)⁻¹ * (P.frame k o 0)⁻¹
  have hC₀ : C 0 = 1 := by simp only [C,hb₀,inv_one,mul_one,mul_inv_cancel]
  have hC (t : ℝ) (ht : t ∈ W) (p : Path o o) :
      D.transport t p * C t = C t * D.transport 0 p := by
    have he := (hsub ht).2.2 p
    calc
      _ = (P.frame k o t * (b t)⁻¹) * conjBy (b t) (H t p) * (P.frame k o 0)⁻¹ := by
        unfold C H conjBy
        group
      _ = C t * D.transport 0 p := by
        rw [he]
        unfold H C
        group
  obtain ⟨p,hB₀,hB⟩ := parallelExtension D h₀ o C hC₀ W hWI hC
  let B (x : X) (t : ℝ) := D.transport t (p x) * C t * (D.transport 0 (p x))⁻¹
  refine ⟨W,hopen.mem_nhds hw₀,hWI,B,hB₀,?_,hB⟩
  intro x t ht i j hi hti hj htj
  let R := (P.frame k o 0)⁻¹ * (D.transport 0 (p x))⁻¹ * P.frame i x 0
  have hp := D.smoothAlong k j (p x) t hko (hsub ht).1 hj htj
  have hr : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun _ : ℝ => R) t := contMDiffAt_const
  have hmid : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞
      (fun s => (P.frame j x s)⁻¹ * B x s * P.frame i x 0) t := by
    apply ((hp.mul (hsub ht).2.1.inv).mul hr).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by
      change (P.frame j x s)⁻¹ * B x s * P.frame i x 0 =
        ((P.frame j x s)⁻¹ * D.transport s (p x) * P.frame k o s) * (b s)⁻¹ * R
      simp only [B,C,R,mul_assoc]
  have hx := mem_of_mem_nhds (D.patch_mem x)
  have hleft := D.localSmooth j x x t hj hj hx htj
  have hright := (D.localSmooth i x x 0 hi hi hx hti).reparam (zeroTimeReg x t)
  have hmiddle : GReg E (fun _ : X => fun s => (P.frame j x s)⁻¹ * B x s * P.frame i x 0) x t :=
    GReg.ofTime hmid
  apply ((hleft.mul hmiddle).mul hright.inv).congr
  have hfst : ContinuousAt (fun z : X × ℝ => z.1) (x,t) := continuousAt_fst
  have hsnd : ContinuousAt (fun z : X × ℝ => z.2) (x,t) := continuousAt_snd
  filter_upwards [hfst.preimage_mem_nhds (D.patch_mem x),
    hsnd.preimage_mem_nhds (hopen.mem_nhds ht)] with z hz hzt
  obtain ⟨q,hq⟩ := D.paths x z.1 hz
  have he : D.transport z.2 q * B x z.2 = B z.1 z.2 * D.transport 0 q := hB q z.2 hzt
  rw [D.short x z.1 hz q hq z.2 (hWI hzt),D.short x z.1 hz q hq 0 h₀] at he
  have he' : B z.1 z.2 = D.localT x z.1 z.2 * B x z.2 * (D.localT x z.1 0)⁻¹ := by
    rw [he]
    group
  change (P.frame j z.1 z.2)⁻¹ * B z.1 z.2 * P.frame i z.1 0 =
    ((P.frame j z.1 z.2)⁻¹ * D.localT x z.1 z.2 * P.frame j x z.2 *
      ((P.frame j x z.2)⁻¹ * B x z.2 * P.frame i x 0)) *
      ((P.frame i z.1 0)⁻¹ * D.localT x z.1 0 * P.frame i x 0)⁻¹
  rw [he']
  group

end ComplexFiberBundle.Geometry.Energy.GaugeVariation
end
