ArithmeticCircuitGeometry
=========================

Arithmetic Circuit Geometry (ACG) studies resource conversion under ports and
protocols: given ports and a protocol, which resources can be converted into
which, and at what cost. Entropy spectra, metric geometry, conservation laws,
entropy supermartingales and variational extrema provide the bounds and
witnesses.

## Layout

```text
ArithmeticCircuitGeometry/
├── Readme.md
├── Cargo.toml
├── package.json
├── documentation/
│   ├── README.md
│   ├── chapters/                 # ACGN textbook
│   ├── blueprint/                # theorems and formalization mapping
│   └── references.bib
└── projects/
    ├── arithmetic-circuit-geometry.lean/   # definitions and proofs
    ├── arithmetic-circuit-geometry.rs/     # execution, search, certificates
    └── arithmetic-circuit-geometry.ts/     # SDK, textbook, interactive labs
```

- **Lean** carries the mathematical objects, general theorems and strict proofs.
- **Rust** carries finite protocol execution, resource-conversion enumeration,
  counterexample search and certificate checking.
- **TypeScript** carries the SDK, the online textbook and interactive
  experiments. The single command, `acg`, loads the Rust Node-API library.

```sh
npm ci
npm run build:native --workspace acg-sdk
npm run build --workspace acg-sdk
npm run acg -- replay specifications/fixtures/eq-2-send-all.json
npm run acg -- audit
npm run acg -- figure eq2-collision --out target/preview
npm run acg -- figures check
```

`npm run gen --workspace acg-homepage` refreshes the offline audit from the
same SDK.

## Emoji Comment

| Emoji  | Meaning                      |  
|--------|------------------------------|  
| 🎂     | Project initialized!         |  
| 🎉     | Release new version          |  
| 🧪🔮   | Experimental code            |   
| 🔧🐛🐞 | Bug fix                      |  
| 🔒     | Security fix                 |  
| 🐣🐤🐥 | Add feature                  |  
| 📝🎀   | Documentation                |  
| 🚀     | Performance improve!         |  
| 🚧     | Work in progress             |  
| 🚨     | Test coverage improve!       |  
| 🚥     | CI improve!                  |  
| 🔥     | Remove code or files         |
| 🧹     | Code refactor                |
| 📈     | Add analytics or branch code |
| 🤖     | Automation fix               |
| 📦     | Update dependencies          |
